import Target

namespace Allocation
open Cardinal
open scoped Cardinal

theorem generic_exists (n d : ℕ) :
    ∃ p : Fin n → Fin d → ℝ, genericPlacement p := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  let x : s → ℝ := Subtype.val
  have hx : IsTranscendenceBasis ℚ x := hs
  have : Infinite s := by
    by_contra! h
    let : Finite s := h
    let := hx.isAlgebraic
    have he := Cardinal.mk_congr hx.1.aevalEquiv.toEquiv
    have hle := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range x)) ℝ
    rw [← he] at hle
    have hsmall : Cardinal.mk (MvPolynomial s ℚ) ≤ ℵ₀ :=
      MvPolynomial.cardinalMk_le_max.trans
        (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)
    exact (aleph0_lt_mk_iff.mpr (inferInstance : Uncountable ℝ)).not_ge
      (hle.trans (max_le hsmall le_rfl))
  let e := Infinite.natEmbedding s
  let f : Fin n × Fin d ↪ s := (Encodable.encode' (α := Fin n × Fin d)).trans e
  exact ⟨fun i j => x (f (i,j)),hx.1.comp f f.injective⟩

end Allocation

namespace Allocation
open MvPolynomial
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

theorem star_independent (hp : genericPlacement p)
    (x : Fin n) (y : Fin d → Fin n) (hy : Function.Injective y)
    (hx : ∀ i, y i ≠ x) :
    LinearIndependent ℝ (fun i => p (y i) - p x) := by
  classical
  let M : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n × Fin d) ℚ) :=
    fun i j => X (y i,j) - X (x,j)
  let f := aeval (R := ℚ) (fun z : Fin n × Fin d => p z.1 z.2)
  let g := aeval (R := ℚ) (fun z : Fin n × Fin d => if z.1 = y z.2 then (1:ℚ) else 0)
  have hM : g.mapMatrix M = 1 := by
    ext i j
    change g (X (y i,j) - X (x,j)) = _
    simp [g, hy.eq_iff, (hx j).symm, Matrix.one_apply]
  have hne : M.det ≠ 0 := by
    intro h
    have he := g.map_det M
    rw [h, map_zero, hM, Matrix.det_one] at he
    exact zero_ne_one he
  have he : f.mapMatrix M = (fun i => p (y i) - p x : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    change f (X (y i,j) - X (x,j)) = _
    simp [f]
  have hdet : (f.mapMatrix M).det ≠ 0 := by
    rw [← f.map_det]
    intro h
    exact hne (hp (show f M.det = f 0 by rw [map_zero,h]))
  rw [he] at hdet
  exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

lemma independent_on (hp : genericPlacement p) (x : Fin n) (T : Finset (Fin n))
    (hc : T.card = d) (hx : x ∉ T) :
    LinearIndepOn ℝ (fun i => p i - p x) ↑T := by
  classical
  let e := T.equivFinOfCardEq hc
  have hi := star_independent hp x (fun i => (e.symm i).val)
    (fun _ _ h => e.symm.injective (Subtype.ext h))
    (fun i h => hx (h ▸ (e.symm i).property))
  change LinearIndependent ℝ (fun i : T => p i - p x)
  simpa [Function.comp_def] using hi.comp e e.injective

theorem stress (hp : genericPlacement p) (W : Finset (Fin n)) (hw : W.card = d+2) :
    ∃ c : Fin n → ℝ, (∀ i ∈ W, c i ≠ 0) ∧
      ∑ i ∈ W, c i = 0 ∧ ∑ i ∈ W, c i • p i = 0 := by
  classical
  let a := fun i => (p i, (1:ℝ))
  have hdep : ¬ LinearIndepOn ℝ a ↑W := by
    intro hi
    have h := LinearIndependent.fintype_card_le_finrank hi
    simp [Module.finrank_prod,hw] at h
  obtain ⟨c,hc,j,hj,hne⟩ := not_linearIndepOn_finset_iff.mp hdep
  have h0 : ∑ i ∈ W, c i = 0 := by
    simpa [a,Prod.snd_sum] using congrArg Prod.snd hc
  have h1 : ∑ i ∈ W, c i • p i = 0 := by
    simpa [a,Prod.fst_sum] using congrArg Prod.fst hc
  refine ⟨c,?_,h0,h1⟩
  intro i hi hz
  have hij : j ≠ i := by rintro rfl; contradiction
  let S := W.erase i
  have hjS : j ∈ S := mem_erase.mpr ⟨hij,hj⟩
  have hs : S.card = d+1 := by simp [S,card_erase_of_mem hi,hw]
  have hsum : ∑ k ∈ S, c k = 0 := by
    rw [← add_sum_erase W c hi,hz,zero_add] at h0
    exact h0
  have he : ∑ k ∈ S, c k • (p k - p j) = 0 := by
    rw [← add_sum_erase W (fun k => c k • p k) hi,hz,zero_smul,zero_add] at h1
    change ∑ k ∈ S, c k • p k = 0 at h1
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hsum,h1,zero_smul,sub_zero]
  rw [← add_sum_erase S _ hjS,sub_self,smul_zero,zero_add] at he
  have hk := independent_on hp j (S.erase j)
    (by rw [card_erase_of_mem hjS,hs]; omega) (notMem_erase _ _)
  have hzero := linearIndepOn_finset_iff.mp hk c he
  rw [← add_sum_erase S c hjS,sum_eq_zero hzero,add_zero] at hsum
  exact hne hsum
end Allocation

namespace Allocation
open Finset
abbrev Vec (n d : ℕ) := Fin n × Fin d → ℝ
variable {n d : ℕ} (p : Fin n → Fin d → ℝ)

def half (i j : Fin n) : Vec n d :=
  fun z => if z.1 = i then p i z.2 - p j z.2 else 0

def bar (i j : Fin n) : Vec n d := half p i j + half p j i

theorem bar_comm (i j : Fin n) : bar p i j = bar p j i := add_comm _ _

@[simp] theorem bar_diag (i : Fin n) : bar p i i = 0 := by
  ext z
  simp [bar,half]

theorem bar_eq_row (G : SimpleGraph (Fin n))
    (e : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}) :
    bar p e.val.1 e.val.2 = rigidityMatrix G p e := by
  ext z
  have h := e.property.1.ne
  simp only [bar,half,Pi.add_apply,rigidityMatrix]
  split_ifs with h1 h2 <;> grind

lemma stress_cancel (W : Finset (Fin n)) (c : Fin n → ℝ)
    (h0 : ∑ i ∈ W, c i = 0) (h1 : ∑ i ∈ W, c i • p i = 0) :
    ∑ e ∈ W ×ˢ W, (c e.1 * c e.2) • bar p e.1 e.2 = 0 := by
  have lone (i : Fin n) : ∑ j ∈ W, (c i * c j) • half p i j = 0 := by
    funext z
    by_cases h : z.1 = i
    · have h2 := congrFun h1 z.2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, half, h, ↓reduceIte, smul_eq_mul, Pi.zero_apply,
        mul_assoc]
      rw [← mul_sum]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, h0, h2, zero_mul, sub_zero, mul_zero]
    · simp [Finset.sum_apply,half,h]
  rw [sum_product]
  simp only [bar,smul_add,sum_add_distrib,lone,zero_add]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by simpa only [mul_comm] using lone i

lemma pair_in (W : Finset (Fin n)) (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W)
    (hne : x ≠ y) (L : Submodule ℝ (Vec n d))
    (f : Fin n → Fin n → Vec n d) (hs : f y x = f x y)
    (hz : ∑ e ∈ W ×ˢ W, f e.1 e.2 = 0)
    (ho : ∀ i ∈ W, ∀ j ∈ W, ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → f i j ∈ L) :
    f x y ∈ L := by
  let A := W ×ˢ W
  have ha : (x,y) ∈ A := mem_product.mpr ⟨hx,hy⟩
  have hb : (y,x) ∈ A.erase (x,y) :=
    mem_erase.mpr ⟨by simp [hne.symm], mem_product.mpr ⟨hy,hx⟩⟩
  let g := fun e : Fin n × Fin n => f e.1 e.2
  have hrest : ∑ e ∈ (A.erase (x,y)).erase (y,x), g e ∈ L := by
    apply L.sum_mem
    rintro ⟨i,j⟩ h
    simp only [A,mem_erase,mem_product,ne_eq,Prod.mk.injEq] at h
    exact ho i h.2.2.1 j h.2.2.2 h.2.1 h.1
  change ∑ e ∈ A, g e = 0 at hz
  rw [← add_sum_erase A g ha,← add_sum_erase _ g hb,← add_assoc] at hz
  have he : f x y + f y x ∈ L := by
    rw [show f x y + f y x = _ from eq_neg_of_add_eq_zero_left hz]
    exact L.neg_mem hrest
  rw [hs,← two_smul ℝ] at he
  exact (L.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp he

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

lemma clique_in (hp : genericPlacement p) (W : Finset (Fin n)) (hw : W.card = d+2)
    (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y)
    (L : Submodule ℝ (Vec n d))
    (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → bar p i j ∈ L) :
    bar p x y ∈ L := by
  obtain ⟨c,hc,h0,h1⟩ := stress hp W hw
  apply (L.smul_mem_iff (mul_ne_zero (hc x hx) (hc y hy))).mp
  refine pair_in W x y hx hy hne L (fun i j => (c i * c j) • bar p i j)
    ?_ (stress_cancel p W c h0 h1) ?_
  · rw [mul_comm,bar_comm]
  · intro i hi j hj a b
    apply L.smul_mem
    by_cases hij : i = j
    · subst j
      simp
    exact h i hi j hj hij a b

def supported (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n))
    (L : Submodule ℝ (Vec n d)) : Prop := ∀ i j, G.Adj i j → bar p i j ∈ L

theorem supported.fill {G H : SimpleGraph (Fin n)} {L : Submodule ℝ (Vec n d)}
    (hG : supported p G L) (hp : genericPlacement p) (e : fills (d+2) G H) :
    supported p H L := by
  obtain ⟨x,y,hne,_,he,W,hw,hx,hy,hW⟩ := e
  have hxy : bar p x y ∈ L := by
    apply clique_in hp W hw x y hx hy hne
    intro i hi j hj hij h1 h2
    exact hG i j (((he i j).mp (hW i hi j hj hij)).resolve_right (not_or.mpr ⟨h1,h2⟩))
  intro i j hij
  rcases (he i j).mp hij with hij|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hG i j hij
  · exact hxy
  · rw [bar_comm]
    exact hxy

noncomputable def rows (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n)) :=
  Submodule.span ℝ (Set.range (rigidityMatrix G p))

theorem rows_support (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    supported p G (rows p G) := by
  have h (i j : Fin n) (lt : i < j) (a : G.Adj i j) : bar p i j ∈ rows p G :=
    Submodule.subset_span ⟨⟨(i,j),lt,a⟩,(bar_eq_row p G ⟨(i,j),lt,a⟩).symm⟩
  intro i j a
  rcases a.ne.lt_or_gt with lt | gt
  · exact h i j lt a
  · rw [bar_comm]
    exact h j i gt a.symm

theorem full_support {G : SimpleGraph (Fin n)} (hp : genericPlacement p)
    (path : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    supported p ⊤ (rows p G) := by
  generalize (⊤ : SimpleGraph (Fin n)) = H at path ⊢
  induction path with
  | refl => exact rows_support G p
  | tail _ e ih => exact ih.fill hp e

theorem rank_rows (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    (rigidityMatrix G p).rank = Module.finrank ℝ (rows p G) :=
  Matrix.rank_eq_finrank_span_row _

end Allocation

namespace Allocation
open Finset Module
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

def atVertex (L : Submodule ℝ (Vec n d)) (x : Fin n) : L →ₗ[ℝ] (Fin d → ℝ) where
  toFun v j := -v.val (x,j)
  map_add' := by intros; ext; simp [add_comm]
  map_smul' := by intros; ext; simp

lemma projected_rank (hp : genericPlacement p) (hn : d < n)
    (L : Submodule ℝ (Vec n d)) (x : Fin n) (S : Finset (Fin n)) (hx : x ∉ S)
    (h : ∀ i ∈ S, bar p x i ∈ L) :
    min d S.card ≤ finrank ℝ (LinearMap.range (atVertex L x)) := by
  classical
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (min_le_right d S.card)
  have hs : T ⊆ univ.erase x := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; exact hx (hT hi),mem_univ _⟩
  obtain ⟨U,htu,hu,huc⟩ := exists_subsuperset_card_eq hs
    (hc.le.trans (min_le_left _ _)) (by simp; omega : d ≤ (univ.erase x).card)
  have hind := independent_on hp x U huc (fun e => notMem_erase x _ (hu e))
  have hli : LinearIndependent ℝ (fun i : T => p i - p x) :=
    hind.mono (show (T : Set (Fin n)) ⊆ U from fun _ hi => htu hi)
  have hle : Submodule.span ℝ (Set.range (fun i : T => p i - p x)) ≤
      LinearMap.range (atVertex L x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : x ≠ i.val := (mem_erase.mp (hs i.property)).1.symm
    refine ⟨⟨_, h i (hT i.property)⟩,?_⟩
    ext j
    simp [atVertex, bar, half, he]
  have b := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli,Fintype.card_coe,hc] at b

theorem rank_lower_aux (hp : genericPlacement p) (hn : d < n)
    (S : Finset (Fin n)) (L : Submodule ℝ (Vec n d))
    (h : ∀ i ∈ S, ∀ j ∈ S, bar p i j ∈ L) :
    d * S.card + (d+1-S.card).choose 2 ≤ finrank ℝ L + (d+1).choose 2 := by
  classical
  induction S using Finset.induction_on generalizing L with
  | empty => simp
  | @insert x S hx ih =>
    let f := atVertex L x
    have hr := projected_rank hp hn L x S hx
      (fun i hi => h x (mem_insert_self _ _) i (mem_insert_of_mem hi))
    let K := (LinearMap.ker f).map L.subtype
    have hk : ∀ i ∈ S, ∀ j ∈ S, bar p i j ∈ K := by
      intro i hi j hj
      have hxi : x ≠ i := by rintro rfl; contradiction
      have hxj : x ≠ j := by rintro rfl; contradiction
      refine ⟨⟨_, h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)⟩,?_,rfl⟩
      apply LinearMap.mem_ker.mpr
      ext k
      simp [f,atVertex,bar,half,hxi,hxj]
    have hb := ih K hk
    unfold K at hb
    rw [Submodule.finrank_map_subtype_eq] at hb
    have ht := f.finrank_range_add_finrank_ker
    change min d S.card ≤ finrank ℝ (LinearMap.range f) at hr
    rw [card_insert_of_notMem hx,Nat.mul_succ]
    have he : (d+1-S.card).choose 2 = (d+1-(S.card+1)).choose 2 + (d-S.card) := by
      by_cases hsd : S.card ≤ d
      · rw [show d+1-S.card = (d-S.card)+1 by omega,
            show d+1-(S.card+1) = d-S.card by omega,Nat.choose_succ_succ,Nat.choose_one_right]
        exact Nat.add_comm _ _
      · rw [show d+1-S.card = 0 by omega,show d+1-(S.card+1) = 0 by omega,
            show d-S.card = 0 by omega]; simp
    omega
end Allocation

namespace Allocation
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}
open SimpleGraph
abbrev Edge (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

def orient (G : SimpleGraph (Fin n)) (e : Edge G) : G.edgeSet :=
  ⟨s(e.val.1,e.val.2),e.property.2⟩

lemma orient_bij (G : SimpleGraph (Fin n)) : Function.Bijective (orient G) := by
  constructor
  · rintro ⟨⟨a,b⟩,hab,h⟩ ⟨⟨u,v⟩,huv,_⟩ he
    change a < b at hab
    change u < v at huv
    have he' : s(a,b) = s(u,v) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact False.elim (lt_asymm hab huv)
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change G.Adj a b at he
      rcases he.ne.lt_or_gt with h|h
      · exact ⟨⟨(a,b),h,he⟩,rfl⟩
      exact ⟨⟨(b,a),h,he.symm⟩,Subtype.ext Sym2.eq_swap⟩

lemma rank_le_edges (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    (rigidityMatrix G p).rank ≤ G.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite (Edge G)
  let := Fintype.ofFinite G.edgeSet
  rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_congr (Equiv.ofBijective _ (orient_bij G))]
  exact Matrix.rank_le_card_height _

lemma rank_lower {G : SimpleGraph (Fin n)} (hp : genericPlacement p)
    (hn : d < n) (path : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    d*n - (d+1).choose 2 ≤ (rigidityMatrix G p).rank := by
  have h := rank_lower_aux hp hn Finset.univ (rows p G) (by
    intro i _ j _
    by_cases h : i = j
    · subst j; simp
    exact full_support hp path i j h)
  rw [Finset.card_univ,Fintype.card_fin,← rank_rows] at h
  omega

lemma bound_of_path {G : SimpleGraph (Fin n)} (hn : d < n)
    (path : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    d*n - (d+1).choose 2 ≤ G.edgeSet.ncard := by
  obtain ⟨p,hp⟩ := generic_exists n d
  exact (rank_lower hp hn path).trans (rank_le_edges G p)

lemma rigid_of_sat {G : SimpleGraph (Fin n)} (hn : d < n)
    (hs : minimalSat (d+2) G) : rigidAt d G := by
  intro p hp
  have hc : G.edgeSet.ncard = d*n - (d+1).choose 2 := by simpa using hs.2
  exact le_antisymm ((rank_le_edges G p).trans hc.le) (rank_lower hp hn hs.1)

lemma bound_of_rigid {G : SimpleGraph (Fin n)} (hr : rigidAt d G) :
    d*n - (d+1).choose 2 ≤ G.edgeSet.ncard := by
  obtain ⟨p,hp⟩ := generic_exists n d
  exact (hr p hp).ge.trans (rank_le_edges G p)

theorem no_redundancy {G : SimpleGraph (Fin n)} (hr : rigidAt d G)
    (hc : G.edgeSet.ncard = d*n - (d+1).choose 2) {x y : Fin n} (h : G.Adj x y)
    (hp : genericPlacement p) : bar p x y ∉ rows p (G.deleteEdges {s(x,y)}) := by
  intro hxy
  let H := G.deleteEdges {s(x,y)}
  have hs : supported p G (rows p H) := by
    intro i j hij
    by_cases h' : s(i,j) = s(x,y)
    · rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hxy
      · rw [bar_comm]; exact hxy
    exact rows_support H p i j (deleteEdges_adj.mpr ⟨hij,h'⟩)
  have hle : rows p G ≤ rows p H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rw [← bar_eq_row]
    exact hs _ _ e.property.2
  have hrank := Submodule.finrank_mono hle
  rw [← rank_rows,← rank_rows,show (rigidityMatrix G p).rank = _ from hr p hp,← hc] at hrank
  have hlt : H.edgeSet.ncard < G.edgeSet.ncard := by
    unfold H
    rw [edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_lt_of_mem (show s(x,y) ∈ G.edgeSet from h)
  exact hlt.not_ge (hrank.trans (rank_le_edges H p))
end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ}

structure ClosedOn (d : ℕ) (U : Finset (Fin n)) (R : Fin n → Fin n → Prop) : Prop where
  diag : ∀ i, R i i
  symm : ∀ {i j}, R i j → R j i
  step : ∀ (W : Finset (Fin n)), W ⊆ U → W.card = d+2 →
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      (∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → R i j) → R x y

def Includes (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (F : Set (Sym2 (Fin n))) (R : Fin n → Fin n → Prop) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, G.Adj i j ∨ s(i,j) ∈ F → R i j

def CompleteSide (d : ℕ) (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (F : Set (Sym2 (Fin n))) : Prop :=
  ∀ R, ClosedOn d U R → Includes G U F R → ∀ i ∈ U, ∀ j ∈ U, R i j

theorem path_le {G H : SimpleGraph (Fin n)}
    (e : Relation.ReflTransGen (fills (d+2)) G H) : G ≤ H := by
  induction e with
  | refl => exact le_rfl
  | tail _ e ih =>
    obtain ⟨_,_,_,_,adj,_⟩ := e
    exact le_trans ih (fun i j h => (adj i j).mpr (.inl h))

lemma maximal_path (G : SimpleGraph (Fin n)) (d : ℕ) :
    ∃ H, Relation.ReflTransGen (fills (d+2)) G H ∧
      ClosedOn d univ (fun i j => i = j ∨ H.Adj i j) := by
  classical
  let A := univ.filter (Relation.ReflTransGen (fills (d+2)) G)
  have ha : G ∈ A := mem_filter.mpr ⟨mem_univ _,.refl⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image A (fun H => H.edgeSet.ncard) ⟨_,ha⟩
  have hpath := (mem_filter.mp hH).2
  refine ⟨H,hpath,fun _ => .inl rfl,fun e => e.imp Eq.symm Adj.symm,?_⟩
  intro W _ hw x hx y hy hxy h
  by_contra hd
  have hn : ¬ H.Adj x y := fun a => hd (.inr a)
  let K := H ⊔ SimpleGraph.fromRel (fun i j => i = x ∧ j = y)
  have e (i j) : K.Adj i j ↔ H.Adj i j ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x) := by
    simp only [K,sup_adj,SimpleGraph.fromRel_adj]
    grind
  have he : fills (d+2) H K := by
    refine ⟨x,y,hxy,hn,e,W,hw,hx,hy,?_⟩
    intro i hi j hj hij
    rw [e]
    by_cases h1 : i=x ∧ j=y
    · exact .inr (.inl h1)
    by_cases h2 : i=y ∧ j=x
    · exact .inr (.inr h2)
    exact .inl ((h i hi j hj hij h1 h2).resolve_left hij)
  have hlt : H < K := by
    refine lt_of_le_not_ge le_sup_left (fun hle => hn (hle ?_))
    exact (e x y).mpr (.inr (.inl ⟨rfl,rfl⟩))
  exact (Set.ncard_lt_ncard (edgeSet_strict_mono hlt)).not_ge
    (hmax K (mem_filter.mpr ⟨mem_univ _,hpath.tail he⟩))

abbrev loc (U : Finset (Fin n)) := U.orderEmbOfFin rfl

lemma loc_mem (U : Finset (Fin n)) (i : Fin U.card) : loc U i ∈ U :=
  orderEmbOfFin_mem U rfl i

lemma exists_loc {U : Finset (Fin n)} {x : Fin n} (hx : x ∈ U) : ∃ i, loc U i = x := by
  change x ∈ Set.range (U.orderEmbOfFin rfl)
  rwa [range_orderEmbOfFin]

lemma pull_closed {U : Finset (Fin n)} {R : Fin U.card → Fin U.card → Prop}
    (hr : ClosedOn d univ R) (f : Fin n → Fin U.card) (hf : Function.LeftInverse f (loc U)) :
    ClosedOn d U (fun i j => R (f i) (f j)) := by
  have hi : Set.InjOn f ↑U := by
    intro i h j k he
    obtain ⟨a,rfl⟩ := exists_loc (U := U) h
    obtain ⟨b,rfl⟩ := exists_loc (U := U) k
    rw [hf a,hf b] at he
    rw [he]
  refine ⟨fun _ => hr.diag _,fun h => hr.symm h,?_⟩
  intro W hw hc x hx y hy hxy h
  apply hr.step (W.image f) (subset_univ _) (by
    rw [card_image_of_injOn (hi.mono (show (W : Set (Fin n)) ⊆ (U : Set (Fin n)) from fun _ h => hw h)),hc])
    _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) (fun e => hxy (hi (hw hx) (hw hy) e))
  intro i h1 j h2 hij a b
  obtain ⟨i,hi, rfl⟩ := mem_image.mp h1
  obtain ⟨j,hj, rfl⟩ := mem_image.mp h2
  exact h i hi j hj (fun e => hij (congrArg f e))
    (fun e => a (e.imp (congrArg f) (congrArg f)))
    (fun e => b (e.imp (congrArg f) (congrArg f)))

theorem percolate {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {F : Set (Sym2 (Fin n))} (hu : U.Nonempty) (hc : CompleteSide d G U F) :
    Relation.ReflTransGen (fills (d+2)) (sideGraph G U F) ⊤ := by
  classical
  have : Nonempty (Fin U.card) := ⟨⟨0,card_pos.mpr hu⟩⟩
  let f := Function.invFun (loc U)
  have hf : Function.LeftInverse f (loc U) := Function.leftInverse_invFun (loc U).injective
  obtain ⟨H,path,cl⟩ := maximal_path (sideGraph G U F) d
  have he : H = ⊤ := by
    apply top_unique
    intro i j hij
    have h := hc _ (pull_closed cl f hf) (by
      intro a ha b hb h
      obtain ⟨u,rfl⟩ := exists_loc ha
      obtain ⟨v,rfl⟩ := exists_loc hb
      rw [hf u,hf v]
      by_cases huv : u = v
      · exact .inl huv
      exact .inr (path_le path (show (sideGraph G U F).Adj u v from ⟨huv,h⟩)))
      _ (loc_mem U i) _ (loc_mem U j)
    rw [hf i,hf j] at h
    exact h.resolve_left hij
  rwa [← he]

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {R : Fin n → Fin n → Prop}

lemma attach (hr : ClosedOn d U R) {B : Finset (Fin n)} (hb : B ⊆ U)
    (hc : B.card = d) (hcl : ∀ i ∈ B, ∀ j ∈ B, R i j)
    {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U)
    (h1 : ∀ i ∈ B, R x i) (h2 : ∀ i ∈ B, R y i) : R x y := by
  classical
  by_cases h : x = y
  · subst y; exact hr.diag _
  by_cases hxb : x ∈ B
  · exact hr.symm (h2 x hxb)
  by_cases hyb : y ∈ B
  · exact h1 y hyb
  apply hr.step (insert x (insert y B)) (insert_subset hx (insert_subset hy hb))
    (by simp [h,hxb,hyb,hc]) x (mem_insert_self _ _) y (by simp) h
  intro i hi j hj _ a b
  have h3 (k) (hk : k ∈ B) := hr.symm (h1 k hk)
  have h4 (k) (hk : k ∈ B) := hr.symm (h2 k hk)
  simp only [mem_insert] at hi hj
  grind

lemma closed_path {H : SimpleGraph (Fin n)} (hr : ClosedOn d univ R)
    (h : ∀ i j, G.Adj i j → R i j) (p : Relation.ReflTransGen (fills (d+2)) G H) :
    ∀ i j, H.Adj i j → R i j := by
  induction p with
  | refl => exact h
  | tail _ e ih =>
    obtain ⟨x,y,ne,_,adj,W,hw,hx,hy,cl⟩ := e
    have he := hr.step W (subset_univ _) hw x hx y hy ne (by
      intro i hi j hj hij a b
      exact ih i j (((adj i j).mp (cl i hi j hj hij)).resolve_right (not_or.mpr ⟨a,b⟩)))
    intro i j hij
    rcases (adj i j).mp hij with a|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ih i j a
    · exact he
    · exact hr.symm he

def joined (U S : Finset (Fin n)) (R : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  (x ∈ U → y ∈ U → R x y) ∧
  (x ∈ U → y ∉ U → ∀ k ∈ S, R x k) ∧
  (y ∈ U → x ∉ U → ∀ k ∈ S, R y k)

lemma joined_symm (hr : ClosedOn d U R) {i j : Fin n} (h : joined U S R i j) :
    joined U S R j i :=
  ⟨fun a b => hr.symm (h.1 b a),h.2.2,h.2.1⟩

lemma boundary (hr : ClosedOn d U R) (hs : S ⊆ U) (hc : S.card = d)
    (hcl : ∀ i ∈ S, ∀ j ∈ S, R i j)
    {W : Finset (Fin n)} (hw : W.card = d+2) {x y : Fin n}
    (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y)
    (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i=x ∧ j=y) → ¬(i=y ∧ j=x) → joined U S R i j)
    (hu : x ∈ U) (hv : y ∉ U) : ∀ k ∈ S, R x k := by
  classical
  let B := (W.erase x).erase y
  have hb (i) (hi : i ∈ B) : i ∈ W ∧ i ≠ x ∧ i ≠ y := by
    simp only [B,mem_erase] at hi
    exact ⟨hi.2.2,hi.2.1,hi.1⟩
  have he (i) (hi : i ∈ B) := h x hx i (hb i hi).1 (hb i hi).2.1.symm
    (fun e => (hb i hi).2.2 e.2) (fun e => hxy e.1)
  by_cases hbu : B ⊆ U
  · have hbc : B.card = d := by
      have h' : y ∈ W.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
      unfold B; rw [card_erase_of_mem h',card_erase_of_mem hx,hw]
      omega
    have good (i) (hi : i ∈ B) : ∀ k ∈ S, R i k :=
      (h i (hb i hi).1 y hy (hb i hi).2.2 (fun e => (hb i hi).2.1 e.1)
        (fun e => (hb i hi).2.2 e.1)).2.1 (hbu hi) hv
    intro k hk
    exact attach hr hbu hbc (fun i hi j hj =>
      attach hr hs hc hcl (hbu hi) (hbu hj) (good i hi) (good j hj)) hu (hs hk)
      (fun i hi => (he i hi).1 hu (hbu hi)) (fun i hi => hr.symm (good i hi k hk))
  obtain ⟨i,hi,hiu⟩ := not_subset.mp hbu
  exact (he i hi).2.1 hu hiu

lemma joined_closed (hr : ClosedOn d U R) (hs : S ⊆ U) (hc : S.card = d)
    (hcl : ∀ i ∈ S, ∀ j ∈ S, R i j) : ClosedOn d univ (joined U S R) := by
  refine ⟨fun i => ⟨fun _ _ => hr.diag i,fun a b => (b a).elim,fun a b => (b a).elim⟩,
    fun h => joined_symm hr h,?_⟩
  intro W _ hw x hx y hy hxy h
  refine ⟨?_,boundary hr hs hc hcl hw hx hy hxy h,
    boundary hr hs hc hcl hw hy hx hxy.symm (fun i hi j hj ij a b => h i hi j hj ij b a)⟩
  intro a b
  by_cases hwu : W ⊆ U
  · exact hr.step W hwu hw x hx y hy hxy fun i hi j hj hij n1 n2 =>
      (h i hi j hj hij n1 n2).1 (hwu hi) (hwu hj)
  obtain ⟨z,hz,hzu⟩ := not_subset.mp hwu
  have hxz : x ≠ z := fun e => hzu (e ▸ a)
  have hyz : y ≠ z := fun e => hzu (e ▸ b)
  exact attach hr hs hc hcl a b
    ((h x hx z hz hxz (fun e => hyz e.2.symm) (fun e => hxy e.1)).2.1 a hzu)
    ((h y hy z hz hyz (fun e => hxy e.1.symm) (fun e => hxz e.2.symm)).2.1 b hzu)

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {R : Fin n → Fin n → Prop}

lemma splitAt_swap (hs : splitAt G d S U V) : splitAt G d S V U := by
  obtain ⟨a,b,c,e,f,g⟩ := hs
  exact ⟨a,(union_comm _ _).trans b,(inter_comm _ _).trans c,f,e,
    fun i hi j hj h => g j hj i hi h.symm⟩

lemma su (hs : splitAt G d S U V) : S ⊆ U := by
  rw [← hs.2.2.1]; exact inter_subset_left

lemma other (hs : splitAt G d S U V) (x : Fin n) (hx : x ∉ U) : x ∈ V \ S := by
  refine mem_sdiff.mpr ⟨?_,fun e => hx (su hs e)⟩
  have h : x ∈ U ∪ V := by rw [hs.2.1]; exact mem_univ x
  exact (mem_union.mp h).resolve_left hx

lemma side_large (hs : splitAt G d S U V) : d < U.card := by
  obtain ⟨x,hx⟩ := hs.2.2.2.1
  rw [← hs.1]
  exact card_lt_card ⟨su hs,fun h => (mem_sdiff.mp hx).2 (h (mem_sdiff.mp hx).1)⟩

theorem project (hs : splitAt G d S U V) (path : Relation.ReflTransGen (fills (d+2)) G ⊤)
    (hr : ClosedOn d U R) (h : ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → R i j)
    (hc : ∀ i ∈ S, ∀ j ∈ S, R i j) : ∀ i ∈ U, ∀ j ∈ U, R i j := by
  have hb {i j : Fin n} (hi : i ∈ U) (hj : j ∉ U) (a : G.Adj i j) : i ∈ S := by
    by_contra e
    exact hs.2.2.2.2.2 i (mem_sdiff.mpr ⟨hi,e⟩) j (other hs j hj) a
  have h0 : ∀ i j, G.Adj i j → joined U S R i j := by
    intro i j hij
    exact ⟨fun a b => h i a j b hij,fun a b => hc i (hb a b hij),
      fun b a => hc j (hb b a hij.symm)⟩
  intro i hi j hj
  by_cases e : i = j
  · subst j; exact hr.diag _
  exact (closed_path (joined_closed hr (su hs) hs.1 hc) h0 path i j e).1 hi hj

end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {F : Set (Sym2 (Fin n))}

def region (U : Finset (Fin n)) (H : SimpleGraph (Fin U.card)) :=
  Sym2.map (loc U) '' H.edgeSet

lemma region_card (U : Finset (Fin n)) (H : SimpleGraph (Fin U.card)) :
    (region U H).ncard = H.edgeSet.ncard :=
  Set.ncard_image_of_injective _ (Sym2.map.injective (loc U).injective)

lemma side_mem (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (F : Set (Sym2 (Fin n)))
    (x y : Fin n) : s(x,y) ∈ region U (sideGraph G U F) ↔
      x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ (G.Adj x y ∨ s(x,y) ∈ F) := by
  constructor
  · rintro ⟨e,h,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change (sideGraph G U F).Adj a b at h
      rw [Sym2.map_mk,Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨loc_mem _ _,loc_mem _ _,(loc U).injective.ne h.ne,h.2⟩
      exact ⟨loc_mem _ _,loc_mem _ _,(loc U).injective.ne h.symm.ne,h.symm.2⟩
  · rintro ⟨hx,hy,ne,g⟩
    obtain ⟨a,rfl⟩ := exists_loc hx
    obtain ⟨b,rfl⟩ := exists_loc hy
    exact ⟨s(a,b),show (sideGraph G U F).Adj a b from ⟨fun e => ne (congrArg _ e),g⟩,rfl⟩

lemma top_mem (S : Finset (Fin n)) (x y : Fin n) : s(x,y) ∈ region S ⊤ ↔
    x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  have he : (⊤ : SimpleGraph (Fin S.card)) = sideGraph ⊤ S ∅ := by
    ext i j
    change i ≠ j ↔ i ≠ j ∧ (loc S i ≠ loc S j ∨ _)
    exact ⟨fun h => ⟨h,.inl ((loc S).injective.ne h)⟩,And.left⟩
  rw [he,side_mem,top_adj]
  tauto

lemma miss_iff (x y : Fin n) :
    s(x,y) ∈ missing G S ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬G.Adj x y := by
  constructor
  · rintro ⟨a,ha,b,hb,ne,h,e⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ha,hb,ne,h⟩
    exact ⟨hb,ha,ne.symm,fun h' => h h'.symm⟩
  · exact fun h => ⟨x,h.1,y,h.2.1,h.2.2.1,h.2.2.2,rfl⟩

theorem count_sides (hs : splitAt G d S U V) (hf : F ⊆ missing G S) :
    (sideGraph G U F).edgeSet.ncard + (sideGraph G V (missing G S \ F)).edgeSet.ncard =
    G.edgeSet.ncard + d.choose 2 := by
  let A := region U (sideGraph G U F)
  let B := region V (sideGraph G V (missing G S \ F))
  let C := region S ⊤
  have he (e : Sym2 (Fin n)) :
      (e ∈ A ∪ B ↔ e ∈ G.edgeSet ∪ C) ∧ (e ∈ A ∩ B ↔ e ∈ G.edgeSet ∩ C) := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hi (z : Fin n) : z ∈ S ↔ z ∈ U ∧ z ∈ V := by rw [← hs.2.2.1,mem_inter]
      have hag : G.Adj x y → (x ∈ U ∧ y ∈ U) ∨ (x ∈ V ∧ y ∈ V) := by
        intro h
        by_cases xU : x ∈ U
        · by_cases yU : y ∈ U
          · exact .inl ⟨xU,yU⟩
          have hy := other hs y yU
          exact .inr ⟨(hi x).mp (show x ∈ S by
            by_contra hx
            exact hs.2.2.2.2.2 x (mem_sdiff.mpr ⟨xU,hx⟩) y hy h) |>.2,(mem_sdiff.mp hy).1⟩
        have hx := other hs x xU
        refine .inr ⟨(mem_sdiff.mp hx).1,?_⟩
        by_contra yV
        exact hs.2.2.2.2.2 y (other (splitAt_swap hs) y yV) x hx h.symm
      have hne : G.Adj x y → x ≠ y := fun h => h.ne
      have hm : s(x,y) ∈ F → x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬G.Adj x y :=
        fun h => (miss_iff x y).mp (hf h)
      simp only [A,B,C,Set.mem_union,Set.mem_inter_iff,side_mem,top_mem,Set.mem_sdiff,
        miss_iff,SimpleGraph.mem_edgeSet]
      have := hi x
      have := hi y
      grind
  have hu : A ∪ B = G.edgeSet ∪ C := Set.ext (fun e => (he e).1)
  have hi : A ∩ B = G.edgeSet ∩ C := Set.ext (fun e => (he e).2)
  have ht : C.ncard = d.choose 2 := by
    unfold C
    rw [region_card,← Set.fintypeCard_eq_ncard,card_edgeSet,card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin,hs.1]
  have eq := Set.ncard_union_add_ncard_inter A B
  rw [hu,hi,Set.ncard_union_add_ncard_inter,ht] at eq
  unfold A B at eq
  rw [region_card,region_card] at eq
  exact eq.symm
end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {F : Set (Sym2 (Fin n))}

def FreeSide (d : ℕ) (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (F : Set (Sym2 (Fin n))) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → s(i,j) ∈ F →
    ∃ R, ClosedOn d U R ∧ Includes G U (F \ {s(i,j)}) R ∧ ¬ R i j

lemma rows_closed {p : Fin n → Fin d → ℝ} (hp : genericPlacement p)
    (L : Submodule ℝ (Vec n d)) :
    ClosedOn d univ (fun i j => bar p i j ∈ L) := by
  refine ⟨by simp,?_,?_⟩
  · intro i j h
    rw [bar_comm]; exact h
  · intro W _ hw x hx y hy hxy h
    exact clique_in hp W hw x y hx hy hxy L h

lemma missing_not_adj {x y : Fin n} (h : s(x,y) ∈ missing G S) : ¬G.Adj x y := by
  obtain ⟨i,_,j,_,_,hn,e⟩ := h
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hn
  · exact fun a => hn a.symm

lemma free_of_rigid (hf : F ⊆ missing G S)
    (hr : rigidAt d (sideGraph G U F))
    (hc : (sideGraph G U F).edgeSet.ncard = d*U.card - (d+1).choose 2) :
    FreeSide d G U F := by
  classical
  intro i hi j hj hne hij
  obtain ⟨a,rfl⟩ := exists_loc hi
  obtain ⟨b,rfl⟩ := exists_loc hj
  have : Nonempty (Fin U.card) := ⟨a⟩
  let f := Function.invFun (loc U)
  have he : Function.LeftInverse f (loc U) := Function.leftInverse_invFun (loc U).injective
  obtain ⟨p,hp⟩ := generic_exists U.card d
  let H := (sideGraph G U F).deleteEdges {s(a,b)}
  have hadj : (sideGraph G U F).Adj a b := ⟨fun e => hne (congrArg _ e),.inr hij⟩
  refine ⟨_,pull_closed (rows_closed hp (rows p H)) f he,?_,?_⟩
  · intro i hi j hj h
    obtain ⟨u,rfl⟩ := exists_loc hi
    obtain ⟨v,rfl⟩ := exists_loc hj
    rw [he u,he v]
    by_cases huv : u = v
    · subst v; simp
    apply rows_support H p
    refine deleteEdges_adj.mpr ⟨⟨huv,h.imp_right (fun w => w.1)⟩,?_⟩
    intro hs
    change s(u,v) = s(a,b) at hs
    have heq : s(loc U u, loc U v) = s(loc U a,loc U b) := by
      rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact Sym2.eq_swap
    rcases h with h|h
    · exact missing_not_adj (heq.symm ▸ hf hij) h
    · exact h.2 heq
  · rw [he a,he b]
    exact no_redundancy hr hc hadj hp

end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {S U V W : Finset (Fin n)} {G H : SimpleGraph (Fin n)}
    {F : Set (Sym2 (Fin n))} {x y : Fin n}

def AllocationOK (G : SimpleGraph (Fin n)) (d : ℕ) (S U V : Finset (Fin n)) : Prop :=
  ∃ F ⊆ missing G S, CompleteSide d G U F ∧ CompleteSide d G V (missing G S \ F) ∧
    ∀ E ⊆ missing G S, FreeSide d G U E → FreeSide d G V (missing G S \ E) → E = F

lemma reverse_alloc (h : AllocationOK G d S V U) : AllocationOK G d S U V := by
  obtain ⟨F,hf,a,b,c⟩ := h
  have dd {E : Set (Sym2 (Fin n))} (he : E ⊆ missing G S) :
      missing G S \ (missing G S \ E) = E := by ext; simp; grind
  refine ⟨_,Set.sdiff_subset,b,by rwa [dd hf],?_⟩
  intro E he u v
  have h' := c _ Set.sdiff_subset v (by rwa [dd he])
  rw [← h',dd he]

structure Inside (G H : SimpleGraph (Fin n)) (d : ℕ) (U : Finset (Fin n)) (x y : Fin n) : Prop where
  ne : x ≠ y
  xu : x ∈ U
  yu : y ∈ U
  adj : ∀ i j, H.Adj i j ↔ G.Adj i j ∨ s(i,j) = s(x,y)
  force : ∀ R, ClosedOn d U R → (∀ i ∈ U, ∀ j ∈ U, G.Adj i j → R i j) → R x y

lemma Inside.push (a : Inside G H d U x y) {R : Fin n → Fin n → Prop}
    (hr : ClosedOn d U R) (h : Includes G U F R) : Includes H U F R := by
  intro i hi j hj e
  rcases e with e|e
  · rcases (a.adj _ _).mp e with e|e
    · exact h i hi j hj (.inl e)
    have hxy := a.force R hr (fun i hi j hj hij => h i hi j hj (.inl hij))
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hxy
    exact hr.symm hxy
  exact h i hi j hj (.inr e)

lemma Inside.sub (a : Inside G H d U x y) : missing H S ⊆ missing G S := by
  rintro e ⟨i,hi,j,hj,ne,na,rfl⟩
  exact ⟨i,hi,j,hj,ne,fun h => na ((a.adj i j).mpr (.inl h)),rfl⟩

lemma Inside.next (a : Inside G H d U x y) (hs : splitAt G d S U V) :
    splitAt H d S U V := by
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,?_⟩
  intro i hi j hj e
  have hn : j ∉ U := fun hj' => (mem_sdiff.mp hj).2 (by
    rw [← hs.2.2.1]; exact mem_inter.mpr ⟨hj',(mem_sdiff.mp hj).1⟩)
  rcases (a.adj _ _).mp e with g|g
  · exact hs.2.2.2.2.2 i hi j hj g
  rcases Sym2.eq_iff.mp g with h|h
  · exact hn (h.2.symm ▸ a.yu)
  exact hn (h.2.symm ▸ a.xu)

lemma Inside.avoid (a : Inside G H d U x y) (h : FreeSide d G U F) :
    s(x,y) ∉ F := by
  intro e
  obtain ⟨R,hr,hg,hn⟩ := h x a.xu y a.yu a.ne e
  exact hn (a.force R hr fun i hi j hj hij => hg i hi j hj (.inl hij))

lemma Inside.keep (a : Inside G H d U x y) (hf : F ⊆ missing G S)
    (e : s(x,y) ∉ F) : F ⊆ missing H S := by
  intro z hz
  obtain ⟨i,hi,j,hj,ne,na,rfl⟩ := hf hz
  exact ⟨i,hi,j,hj,ne,fun h => e (((a.adj i j).mp h).resolve_left na ▸ hz),rfl⟩

lemma Inside.other_edge (a : Inside G H d U x y) (hs : splitAt G d S U V)
    (h : s(x,y) ∉ F) {i j : Fin n} (hi : i ∈ V) (hj : j ∈ V) (e : H.Adj i j) :
    G.Adj i j ∨ s(i,j) ∈ missing G S \ F := by
  by_cases g : G.Adj i j
  · exact .inl g
  have he := ((a.adj _ _).mp e).resolve_left g
  have hu : i ∈ U ∧ j ∈ U := by
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨a.xu,a.yu⟩
    exact ⟨a.yu,a.xu⟩
  refine .inr ⟨(miss_iff _ _).mpr ⟨?_,?_,e.ne,g⟩,by rwa [he]⟩
  · rw [← hs.2.2.1]; exact mem_inter.mpr ⟨hu.1,hi⟩
  rw [← hs.2.2.1]; exact mem_inter.mpr ⟨hu.2,hj⟩

end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {S U V W : Finset (Fin n)} {G H : SimpleGraph (Fin n)}
    {F : Set (Sym2 (Fin n))} {x y : Fin n}

lemma Inside.pull_other (a : Inside G H d U x y) (hs : splitAt G d S U V)
    (h : s(x,y) ∉ F) {R : Fin n → Fin n → Prop}
    (hr : Includes G V (missing G S \ F) R) :
    Includes H V (missing H S \ F) R := by
  intro i hi j hj e
  apply hr i hi j hj
  rcases e with h'|⟨m,nf⟩
  · exact a.other_edge hs h hi hj h'
  exact .inr ⟨a.sub m,nf⟩

lemma Inside.free_other (a : Inside G H d U x y) (hs : splitAt G d S U V)
    (h : s(x,y) ∉ F) (hv : FreeSide d G V (missing G S \ F)) :
    FreeSide d H V (missing H S \ F) := by
  intro i hi j hj ne mem
  obtain ⟨R,hr,hg,hn⟩ := hv i hi j hj ne ⟨a.sub mem.1,mem.2⟩
  refine ⟨R,hr,?_,hn⟩
  intro u hu v hv e
  apply hg u hu v hv
  rcases e with e|⟨⟨m,nf⟩,neq⟩
  · rcases a.other_edge hs h hu hv e with g|m
    · exact .inl g
    refine .inr ⟨m,?_⟩
    intro he
    change s(u,v) = s(i,j) at he
    exact missing_not_adj (show s(u,v) ∈ missing H S by rw [he]; exact mem.1) e
  exact .inr ⟨⟨a.sub m,nf⟩,neq⟩

lemma Inside.back (a : Inside G H d U x y) (hs : splitAt G d S U V)
    (b : AllocationOK H d S U V) : AllocationOK G d S U V := by
  obtain ⟨F,hf,h1,h2,uniq⟩ := b
  have hn : s(x,y) ∉ F := fun e => missing_not_adj (hf e) ((a.adj _ _).mpr (.inr rfl))
  refine ⟨F,hf.trans a.sub,?_,?_,?_⟩
  · intro R hr h
    exact h1 R hr (a.push hr h)
  · intro R hr h
    exact h2 R hr (a.pull_other hs hn h)
  intro E he u v
  apply uniq E (a.keep he (a.avoid u)) _ (a.free_other hs (a.avoid u) v)
  intro i hi j hj ne mem
  obtain ⟨R,hr,hg,hn⟩ := u i hi j hj ne mem
  exact ⟨R,hr,a.push hr hg,hn⟩

lemma make_inside (hne : x ≠ y) (hxy : x ∈ W) (hy : y ∈ W) (hw : W.card = d+2)
    (adj : ∀ i j, H.Adj i j ↔ G.Adj i j ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x))
    (cl : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → H.Adj i j) (hu : W ⊆ U) :
    Inside G H d U x y := by
  refine ⟨hne,hu hxy,hu hy,fun i j => by rw [adj,Sym2.eq_iff],?_⟩
  intro R hr h
  apply hr.step W hu hw x hxy y hy hne
  intro i hi j hj ne a b
  exact h i (hu hi) j (hu hj) (((adj _ _).mp (cl i hi j hj ne)).resolve_right (not_or.mpr ⟨a,b⟩))

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {S U V W : Finset (Fin n)} {G H : SimpleGraph (Fin n)}
    {x y : Fin n}

lemma cross_complete (hs : splitAt G d S U V) (hw : W.card = d+2)
    (adj : ∀ i j, H.Adj i j ↔ G.Adj i j ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x))
    (cl : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → H.Adj i j) (hu : ¬ W ⊆ U) (hv : ¬ W ⊆ V) :
    missing G S = ∅ := by
  classical
  obtain ⟨a,ha,hav⟩ := not_subset.mp hv
  obtain ⟨b,hb,hbu⟩ := not_subset.mp hu
  have ha' := other (splitAt_swap hs) a hav
  have hb' := other hs b hbu
  have hab : a ≠ b := by rintro rfl; exact hbu (mem_sdiff.mp ha').1
  have cross {i j} (hi : i ∈ W) (hj : j ∈ W) (hiu : i ∈ U \ S) (hjv : j ∈ V \ S) :
      s(i,j) = s(x,y) := by
    have ne : i ≠ j := by
      rintro rfl
      exact (mem_sdiff.mp hiu).2 (by
        rw [← hs.2.2.1];exact mem_inter.mpr ⟨(mem_sdiff.mp hiu).1,(mem_sdiff.mp hjv).1⟩)
    exact Sym2.eq_iff.mpr (((adj i j).mp (cl i hi j hj ne)).resolve_left
      (hs.2.2.2.2.2 i hiu j hjv))
  have he := cross ha hb ha' hb'
  let T := (W.erase a).erase b
  have hsub : T ⊆ S := by
    intro i hi
    simp only [T,mem_erase] at hi
    rw [← hs.2.2.1,mem_inter]
    constructor
    · by_contra h
      have e := (cross ha hi.2.2 ha' (other hs i h)).trans he.symm
      exact hi.1 (by simpa [Sym2.eq_iff,hab] using e)
    · by_contra h
      have e := (cross hi.2.2 hb (other (splitAt_swap hs) i h) hb').trans he.symm
      exact hi.2.1 (by simpa [Sym2.eq_iff,hab.symm] using e)
  have ht : T = S := by
    apply eq_of_subset_of_card_le hsub
    have h' : b ∈ W.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
    unfold T
    rw [hs.1,card_erase_of_mem h',card_erase_of_mem ha,hw]
    omega
  apply Set.eq_empty_of_forall_notMem
  rintro e ⟨i,hi,j,hj,ne,na,_⟩
  rw [← ht] at hi hj
  simp only [T,mem_erase] at hi hj
  have he' := Sym2.eq_iff.mpr (((adj i j).mp (cl i hi.2.2 j hj.2.2 ne)).resolve_left na)
  rcases Sym2.eq_iff.mp (he'.trans he.symm) with h|h
  · exact hi.2.1 h.1
  exact hi.1 h.1
end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}

lemma complete_base (hs : splitAt G d S U V)
    (path : Relation.ReflTransGen (fills (d+2)) G ⊤) (hm : missing G S = ∅) :
    CompleteSide d G U ∅ := by
  intro R hr h
  apply project hs path hr (fun i hi j hj hij => h i hi j hj (.inl hij))
  intro i hi j hj
  by_cases ne : i = j
  · subst j; exact hr.diag _
  apply h i (su hs hi) j (su hs hj)
  left
  by_contra a
  have e : s(i,j) ∈ missing G S := ⟨i,hi,j,hj,ne,a,rfl⟩
  rw [hm] at e
  exact e

lemma base (hs : splitAt G d S U V) (path : Relation.ReflTransGen (fills (d+2)) G ⊤)
    (hm : missing G S = ∅) : AllocationOK G d S U V := by
  refine ⟨∅,Set.empty_subset _,complete_base hs path hm,?_,?_⟩
  · rw [hm,Set.sdiff_empty]
    exact complete_base (splitAt_swap hs) path hm
  intro E he _ _
  exact Set.eq_empty_of_subset_empty (hm ▸ he)

theorem build (path : Relation.ReflTransGen (fills (d+2)) G ⊤)
    (hs : splitAt G d S U V) : AllocationOK G d S U V := by
  revert hs
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hs
    apply base hs .refl
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨i,_,j,_,ne,h,_⟩
    exact h ne
  | @head G H e path ih =>
    intro hs
    have hp := path.head e
    obtain ⟨x,y,ne,_,adj,W,hw,hx,hy,cl⟩ := e
    by_cases hu : W ⊆ U
    · have a := make_inside ne hx hy hw adj cl hu
      exact a.back hs (ih (a.next hs))
    by_cases hv : W ⊆ V
    · have a := make_inside ne hx hy hw adj cl hv
      have t := splitAt_swap hs
      exact reverse_alloc (a.back t (reverse_alloc (ih (splitAt_swap (a.next t)))))
    exact base hs hp (cross_complete hs hw adj cl hu hv)
end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {F : Set (Sym2 (Fin n))}

lemma balance (hg : minimalSat (d+2) G) (hs : splitAt G d S U V) (hf : F ⊆ missing G S)
    (hu : d*U.card - (d+1).choose 2 ≤ (sideGraph G U F).edgeSet.ncard)
    (hv : d*V.card - (d+1).choose 2 ≤ (sideGraph G V (missing G S \ F)).edgeSet.ncard) :
    (sideGraph G U F).edgeSet.ncard = d*U.card - (d+1).choose 2 ∧
    (sideGraph G V (missing G S \ F)).edgeSet.ncard = d*V.card - (d+1).choose 2 := by
  have hcount := count_sides hs hf
  have hcard := card_union_add_card_inter U V
  rw [hs.2.1,hs.2.2.1,card_univ,Fintype.card_fin,hs.1] at hcard
  have hm := congrArg (fun x => d*x) hcard
  rw [Nat.mul_add,Nat.mul_add] at hm
  have ha : (d+1).choose 2 = d.choose 2 + d := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
  have hb : d.choose 2 + (d+1).choose 2 = d*d := by
    have eq := Nat.choose_two_right d
    have h : d*(d-1) + d = d*d := by
      cases d with
      | zero => simp
      | succ d => simp only [Nat.add_sub_cancel]; ring
    have ev : 2 ∣ d*(d-1) := by
      obtain ⟨k,e⟩ : ∃ k, d = 2*k ∨ d = 2*k+1 := ⟨d/2,by omega⟩
      rcases e with e|e
      · exact dvd_mul_of_dvd_left ⟨k,e⟩ _
      exact dvd_mul_of_dvd_right ⟨k,by omega⟩ _
    omega
  have h1 := Nat.mul_le_mul_left d (side_large hs).le
  have h2 := Nat.mul_le_mul_left d (side_large (splitAt_swap hs)).le
  have h3 := Nat.mul_le_mul_left d (show d ≤ n by
    have := card_le_univ S
    rw [hs.1,Fintype.card_fin] at this
    exact this)
  have he : G.edgeSet.ncard = d*n - (d+1).choose 2 := by simpa using hg.2
  omega

end Allocation
