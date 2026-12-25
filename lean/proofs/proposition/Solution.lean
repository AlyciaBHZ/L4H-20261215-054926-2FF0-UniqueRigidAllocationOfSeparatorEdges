import Target
import AllocationProof

open Allocation in
theorem wishpool_solution : wishpool_target_prop := by
  intro d n _ _ G hg S U V hs
  obtain ⟨F,hf,hu,hv,unique⟩ := build hg.1 hs
  have h1 := side_large hs
  have h2 := side_large (splitAt_swap hs)
  have a := percolate (Finset.card_pos.mp (by omega)) hu
  have b := percolate (Finset.card_pos.mp (by omega)) hv
  obtain ⟨cu,cv⟩ := balance hg hs hf (bound_of_path h1 a) (bound_of_path h2 b)
  have u : minimalSat (d+2) (sideGraph G U F) := ⟨a,by simpa using cu⟩
  have v : minimalSat (d+2) (sideGraph G V (missing G S \ F)) := ⟨b,by simpa using cv⟩
  refine ⟨F,hf,u,v,?_⟩
  intro E he
  constructor
  · rintro ⟨r,s⟩
    obtain ⟨i,j⟩ := balance hg hs he (bound_of_rigid r) (bound_of_rigid s)
    exact unique E he (free_of_rigid he r i) (free_of_rigid Set.sdiff_subset s j)
  · rintro rfl
    exact ⟨rigid_of_sat h1 u,rigid_of_sat h2 v⟩
