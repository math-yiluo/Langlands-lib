import Langlands.Endoscopy.Weighted.RegularSplitCartan
import Langlands.Endoscopy.Weighted.FiniteFieldAvoidanceProof
import Mathlib.RingTheory.TensorProduct.Finite

open scoped TensorProduct

namespace Langlands.Endoscopy.Weighted

theorem regularSplitCartan : RegularSplitCartanStatement := by
  intro I X Y _ _ _ _ _ _ _ P K _ _
  have hroot (i : I) : rootDifferential K P i (1 ⊗ₜ[ℤ] P.coroot i) = 2 ∧
      rootDifferential K P i ≠ 0 := by
    have heval : rootDifferential K P i (1 ⊗ₜ[ℤ] P.coroot i) = 2 := by
      rw [rootDifferential, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply]
      change algebraMap ℤ K (P.toLinearMap (P.root i) (P.coroot i)) = 2
      rw [P.root_coroot_two, map_ofNat]
    refine ⟨heval, fun hzero ↦ NeZero.ne (2 : K) ?_⟩
    rw [← heval, hzero, LinearMap.zero_apply]
  refine ⟨hroot, ?_⟩
  intro _ hcard
  exact finiteFieldAvoidance K (SplitCartan K Y) I (rootDifferential K P)
    (fun i ↦ (hroot i).2) hcard

end Langlands.Endoscopy.Weighted
