import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the complex general linear matrix coordinates the adjoint action fixes every
element of the enveloping center. -/
def ComplexGeneralLinearEnvelopingCenterStatement : Prop :=
  ∀ (n : ℕ) (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)),
    (∀ g, R.toUnits g = g) →
    ∀ (eP : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool),
    (∀ (z : ℂ) (X : R.lieAlgebra),
      eP (z ⊗ₜ[ℝ] X) = z • complexification (X : MatrixAlgebra n)) →
    ∀ (g : ComplexGroup n) (u : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra),
      u ∈ R.envelopingCenter → R.envelopingAdjoint g u = u

end Langlands.RealReductive
