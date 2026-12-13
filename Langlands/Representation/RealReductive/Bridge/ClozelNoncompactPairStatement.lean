import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.Pair

/-! # The matrix Harish-Chandra pair of U(n−1,1) -/

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura
open scoped TensorProduct

set_option autoImplicit false

/-- The compact group and complex Lie algebra correspond to those of the matrix pair,
with matching compact Lie subalgebras and adjoint actions. -/
def ClozelNoncompactPairStatement : Prop :=
  ∀ n : ℕ,
    let R := clozelNoncompactUnitary n
    let Q := harrisUnitaryPair n Unit ()
    ∃ (eK : R.maximalCompact ≃* harrisUnitaryK n Unit ())
      (eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Unit),
      (∀ k, (eK k).val = k.val) ∧
      (∀ (z : ℂ) (X : R.lieAlgebra), (eL (z ⊗ₜ[ℝ] X)).matrices = z • X.val) ∧
      (∀ X, X ∈ R.kAlgebra ↔ eL X ∈ Q.kAlgebra) ∧
      (∀ k X, eL (R.harishChandraPair.ad k X) = Q.ad (eK k) (eL X))

end Langlands.RealReductive.Bridge
