import Langlands.Endoscopy.Weighted.LeviLattice
import Mathlib.Tactic.Abel

/-! # Proof of the splitting of a lattice condition along a parabolic decomposition -/

namespace Langlands.Endoscopy.Weighted

universe s l m

theorem leviLattice : LeviLatticeStatement.{s, l, m} := by
  intro R _ 𝔤 _ _ 𝔩 _ _ e n nBar lat hR hdisj hgood z N hN
  constructor
  · intro h
    obtain ⟨_, ha, ⟨w, rfl⟩, b, hb, hbn, c, hc, hcn, hsum⟩ := hgood _ h
    have hdiff : e z - e w = (b - N) + c := by
      calc e z - e w = (e z + N) - e w - N := by abel
        _ = (e w + b + c) - e w - N := by rw [hsum]
        _ = (b - N) + c := by abel
    have hu : e z - e w = 0 := by
      refine (Submodule.disjoint_def.mp hR) _ ⟨z - w, map_sub e z w⟩ ?_
      rw [hdiff]
      exact Submodule.add_mem_sup (n.sub_mem hbn hN) hcn
    have hv : b - N = 0 := by
      have h0 : (b - N) + c = 0 := hdiff ▸ hu
      refine (Submodule.disjoint_def.mp hdisj) _ (n.sub_mem hbn hN) ?_
      rw [eq_neg_of_add_eq_zero_left h0]
      exact nBar.neg_mem hcn
    refine ⟨?_, ?_⟩
    · rw [sub_eq_zero.mp hu]
      exact ha
    · rw [← sub_eq_zero.mp hv]
      exact hb
  · rintro ⟨h1, h2⟩
    exact lat.add_mem h1 h2

end Langlands.Endoscopy.Weighted
