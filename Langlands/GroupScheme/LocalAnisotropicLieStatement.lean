import Langlands.GroupScheme.SimplyConnected.AlmostSimpleWeilRestrictionStatement
import Langlands.GroupScheme.SimplyConnected.LocalAnisotropicClassificationStatement
import Langlands.GroupScheme.LieNormOneStatement
import Langlands.GroupScheme.AffineWeilEvaluation
import Langlands.GroupScheme.Lie.FieldExtension

/-! # Trace-zero Lie coordinates for anisotropic almost-simple groups -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace Langlands.GroupScheme
open scoped Lie.FieldLie
open CentralSimpleUnits

/-- Over a nonarchimedean local field, an anisotropic simply connected
almost-simple group has a Weil presentation by a norm-one group. Its
tangent vectors correspond to trace-zero elements by Weil evaluation. -/
def LocalAnisotropicLieStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom],
    IsSimplyConnected G → IsAlmostSimple G → IsAnisotropic G →
    ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (_ : Algebra.IsSeparable K E) (D : Type u) (_ : DivisionRing D) (_ : Algebra E D)
      (_ : FiniteDimensional E D) (_ : Algebra.IsCentral E D)
      (_ : Algebra K D) (_ : IsScalarTower K E D)
      (i : G ≅ AffineWeil.groupScheme K E (normOne E D))
      (e : Additive (lieKernel G K) ≃ₗ[K] LinearMap.ker (CentralSimple.reducedTraceLinear E D)),
      (∀ x, (normOneAffinePointsEquiv E D (CommAlgCat.of (CommRingCat.of E) (DualNumber E))
        (Lie.targetMap (AffineWeil.evaluation K E (normOne E D)) E
          (Lie.kernelFieldExtension (K := E) _ (Lie.targetMap i.hom K x.toMul))).val).val.val =
        1 + DualNumber.eps ⊗ₜ[E] (e x).val) ∧
      ∀ x y, (e ⁅x, y⁆).val = (e x).val * (e y).val - (e y).val * (e x).val

end Langlands.GroupScheme
