import Mathlib

def rigidityMatrix {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    Matrix {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} (Fin n × Fin d) ℝ :=
  fun e z =>
    if z.1 = e.val.1 then p e.val.1 z.2 - p e.val.2 z.2
    else if z.1 = e.val.2 then p e.val.2 z.2 - p e.val.1 z.2
    else 0

def rankRigid {n d : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) : Prop :=
  (rigidityMatrix G p).rank = d * n - Nat.choose (d + 1) 2

def genericPlacement {n d : ℕ} (p : Fin n → Fin d → ℝ) :=
  AlgebraicIndependent ℚ (fun z : Fin n × Fin d => p z.1 z.2)

def minimalRigid {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.edgeSet.ncard = d*n - Nat.choose (d+1) 2 ∧
  ∀ p : Fin n → Fin d → ℝ, genericPlacement p → rankRigid G p

abbrev Bar (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≤ ij.2}

abbrev TiedRow {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2} ⊕ Bar d

noncomputable def tiedDet {n d : ℕ} (G : SimpleGraph (Fin n))
    (a : Fin d ↪ Fin n) (ord : Fin n × Fin d ≃ TiedRow d G)
    (p : Fin n → Fin d → ℝ) (x : Bar d → Fin d → ℝ) : ℝ :=
  Matrix.det (fun i z : Fin n × Fin d =>
    match ord i with
    | .inl e => rigidityMatrix G p e z
    | .inr b => if z.1 = a b.val.1 then p z.1 z.2 - x b z.2 else 0)

def normalized {n d : ℕ} (G : SimpleGraph (Fin n)) (P : (Fin n → Fin d → ℝ) → ℝ) : Prop :=
  ∀ (a : Fin d ↪ Fin n) (g : Fin n × Fin d ≃ TiedRow d G)
    (h : Fin d × Fin d ≃ TiedRow d (⊤ : SimpleGraph (Fin d))),
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ p x, tiedDet G a g p x =
      s * tiedDet ⊤ (Function.Embedding.refl (Fin d)) h (p ∘ a) x * P p

def fills {V : Type} (r : ℕ) (G H : SimpleGraph V) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
    (∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
    ∃ S : Finset V, S.card = r ∧ x ∈ S ∧ y ∈ S ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v

def minimalSat {V : Type} [Fintype V] (r : ℕ) (G : SimpleGraph V) : Prop :=
  Relation.ReflTransGen (fills r) G ⊤ ∧
    G.edgeSet.ncard = (r-2)*Fintype.card V - Nat.choose (r-1) 2

def missing {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Set (Sym2 (Fin n)) :=
  {e | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y ∧ e = s(x,y)}

def sideGraph {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (F : Set (Sym2 (Fin n))) : SimpleGraph (Fin U.card) where
  Adj i j := i ≠ j ∧ (G.Adj (U.orderEmbOfFin rfl i) (U.orderEmbOfFin rfl j) ∨
    s(U.orderEmbOfFin rfl i,U.orderEmbOfFin rfl j) ∈ F)
  symm := by
    constructor
    intro i j h
    rw [Sym2.eq_swap]
    exact ⟨h.1.symm, h.2.imp_left (fun hij => hij.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def splitAt {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (S U V : Finset (Fin n)) :=
  S.card = d ∧ U ∪ V = Finset.univ ∧ U ∩ V = S ∧
  (U \ S).Nonempty ∧ (V \ S).Nonempty ∧
  ∀ u ∈ U \ S, ∀ v ∈ V \ S, ¬ G.Adj u v

def rigidAt {m : ℕ} (d : ℕ) (H : SimpleGraph (Fin m)) :=
  ∀ p : Fin m → Fin d → ℝ, genericPlacement p → rankRigid H p

def wishpool_target_prop : Prop :=
  ∀ d n : ℕ, 2 ≤ d → d+2 ≤ n → ∀ G : SimpleGraph (Fin n),
    minimalSat (d+2) G → ∀ S U V, splitAt G d S U V →
    ∃ F ⊆ missing G S,
      minimalSat (d+2) (sideGraph G U F) ∧
      minimalSat (d+2) (sideGraph G V (missing G S \ F)) ∧
      ∀ E ⊆ missing G S, (rigidAt d (sideGraph G U E) ∧
        rigidAt d (sideGraph G V (missing G S \ E))) ↔ E = F