import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.Cohomology

/-! # Comparing noncompact Euler–Poincaré characteristics -/

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Pair and module identifications transport every relative cohomology space
and identify the two finite Euler sums. -/
def ClozelNoncompactCohomologyStatement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let R := clozelNoncompactUnitary n
    let Q := harrisUnitaryPair n Unit ()
    ∀ (eK : R.maximalCompact ≃* harrisUnitaryK n Unit ())
      (eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Unit),
    (∀ X, X ∈ R.kAlgebra ↔ eL X ∈ Q.kAlgebra) →
    (∀ k X, eL (R.harishChandraPair.ad k X) = Q.ad (eK k) (eL X)) →
    ∀ (P : NoncompactRepresentation n) (W : Type) [AddCommGroup W] [Module ℂ W]
      (ξK : Representation ℂ (noncompactInvolution n).unitary W)
      (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W)
      {V F : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
      (κV : Representation ℂ R.maximalCompact V)
      (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
      (κF : Representation ℂ R.maximalCompact F)
      (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F)
      (v : V ≃ₗ[ℂ] (noncompactFinite n P.action).toSubmodule) (f : F ≃ₗ[ℂ] W),
    (∀ k x, v (κV k x) = (noncompactFinite n P.action).toRepresentation (eK k) (v x)) →
    (∀ X x, v (dV X x) = P.lie (eL X) (v x)) →
    (∀ k x, f (κF k x) = ξK (eK k).val (f x)) →
    (∀ X x, f (dF X x) = ξ (eL X) (f x)) →
    (∀ q : ℕ, Nonempty (harrisUnitaryTensorCohomology
      (noncompactFinite n P.action).toRepresentation P.lie ξK ξ q ≃ₗ[ℂ]
      R.cohomologyWithCoefficients κV dV κF dF q)) ∧
    P.eulerPoincare ξK ξ = R.eulerPoincare κV dV κF dF

end Langlands.RealReductive.Bridge
