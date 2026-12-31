import Langlands.GroupScheme.CentralSimpleNormOne
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.Algebra.CentralSimpleReducedTrace

/-! # The tangent Lie algebra of the reduced-norm-one group -/

noncomputable section
universe u
open AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.GroupScheme.CentralSimpleUnits
open scoped Lie.FieldLie

/-- The coefficient of the infinitesimal parameter identifies the tangent
Lie algebra of the reduced-norm-one group with the trace-zero subspace,
with bracket given by the associative commutator. -/
def NormOneLieStatement : Prop :=
  ∀ (K A : Type u) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [Algebra.IsCentral K A] [IsSimpleRing A],
    ∃ e : Additive (lieKernel (normOne K A) K) ≃ₗ[K]
        LinearMap.ker (CentralSimple.reducedTraceLinear K A),
      (∀ x, ((normOneAffinePointsEquiv K A
        (CommAlgCat.of (CommRingCat.of K) (DualNumber K)) x.toMul.val).val.val :
          DualNumber K ⊗[K] A) = 1 + DualNumber.eps ⊗ₜ[K] (e x).val) ∧
      ∀ x y, (e ⁅x, y⁆).val = (e x).val * (e y).val - (e y).val * (e x).val

end Langlands.GroupScheme.CentralSimpleUnits
