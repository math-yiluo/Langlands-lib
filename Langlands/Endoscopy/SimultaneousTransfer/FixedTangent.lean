import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.Cartan.LieInduction

/-! # Fixed tangents of a twisted centralizer -/

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme

/-- The differential of conjugation by `p θ` fixes precisely the image of
the Lie algebra of the neutral component of the represented centralizer. -/
theorem fixedTangent : FixedTangentStatement := by
  intro F _ G _ θ p Z _ _ i hrep
  refine Eq.trans ?_ (hrep.lie_eq_range_identityComponent F)
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    SubgroupFunctor.mem_lie, mem_endomorphismFixedSubgroup]
  constructor
  · intro hx
    exact congrArg (fun y => y.toMul.val) hx.symm
  · intro hx
    exact Additive.toMul.injective (Subtype.ext hx.symm)

end Langlands.Endoscopy.SimultaneousTransfer
