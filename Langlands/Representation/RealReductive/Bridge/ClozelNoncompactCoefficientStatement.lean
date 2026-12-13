import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # The finite-dimensional coefficient on the noncompact unitary group -/

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Hilbert realization of the coefficient preserving its character and both
Harish-Chandra actions under the matrix identifications. -/
def ClozelNoncompactCoefficientStatement : Prop :=
  ∀ n : ℕ,
    let R := clozelNoncompactUnitary n
    (∀ X : R.lieAlgebra, IsHarrisUnitaryTangent (fun t : ℝ => R.exp (t • X))
      (HarrisUnitaryLieAlgebra.mk X.val)) →
    ∀ (eK : R.maximalCompact ≃* harrisUnitaryK n Unit ())
      (eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Unit),
      (∀ k, (eK k).val = k.val) →
      (∀ (z : ℂ) (X : R.lieAlgebra), (eL (z ⊗ₜ[ℝ] X)).matrices = z • X.val) →
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (ξK : Representation ℂ (noncompactInvolution n).unitary W)
        (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W),
        IsHarrisUnitaryDifferential ξK ξ →
        ∃ (F : HilbertRepresentation.{0,0} (noncompactInvolution n).unitary)
          (e : F.Space ≃ₗ[ℂ] W)
          (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
          (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet))
          (f : harishChandraSpace R F.toFrechet ≃ₗ[ℂ] W),
          FiniteDimensional ℂ F.Space ∧ IsHarishChandraModuleOf R F.toFrechet ρ π ∧
          (∀ g x, e (F.action g x) = ξK g (e x)) ∧
          (∀ g, LinearMap.trace ℂ F.Space (F.action g).toLinearMap = LinearMap.trace ℂ W (ξK g)) ∧
          (∀ x, f x = e x.val) ∧
          (∀ k x, f (ρ k x) = ξK (eK k).val (f x)) ∧
          (∀ X x, f (π X x) = ξ (eL X) (f x))

end Langlands.RealReductive.Bridge
