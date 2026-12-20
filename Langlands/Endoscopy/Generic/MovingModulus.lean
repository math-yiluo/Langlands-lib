import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # The moving modulus of an involutive twist -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Polynomial
universe f k m

/-- The moving block is invertible with the Haar character of multiplication
by two when the roots of the adjoint action are close enough to one. -/
def MovingModulusStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (K : Type k) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [NormedAlgebra F K]
    {M : Type m} [NormedAddCommGroup M] [NormedSpace F M] [FiniteDimensional F M] [ProperSpace M]
    [MeasurableSpace M] [BorelSpace M] (D : M →ₗ[F] M),
    (∀ z : K, aeval z D.charpoly = 0 → ‖z - 1‖ < ‖(2 : K)‖) →
    ∃ C : M ≃L[F] M, (∀ x, C x - x = D x) ∧
      addEquivAddHaarChar C.toContinuousAddEquiv =
        distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) ^ Module.finrank F M

end Langlands.Endoscopy.Generic
