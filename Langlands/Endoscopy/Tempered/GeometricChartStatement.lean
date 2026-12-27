import Langlands.Endoscopy.Weighted.DiagramGeometricExp
import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.Endoscopy.Generic.OrdinaryRows

/-! # Geometric transporters for a rational exponential chart -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel Generic
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

/-- The geometric exponential graph restricts exactly to convergent rational
exponential pairs. The same transporters act on both entries, over the
separable closure and over the ground field, wherever the chart is defined. -/
def GeometricChartStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom],
    (∀ (x : Space G) (g : rationalPoints G),
      DiagramExpPair G (GeometricLie.extend (SeparableClosure F) G x).val
        (twistRationalMap F G g) ↔ IsLieExponential G x g) ∧
    ∀ e : OpenPartialHomeomorph (Space G) (rationalPoints G),
      (∀ x ∈ e.source, IsLieExponential G x (e x)) →
      ConjugacyChart e ∧
      ∀ x ∈ e.source, ∀ y ∈ e.source,
        (∀ a : GeometricLie.Points (SeparableClosure F) G,
          adjoint G (SeparableClosure F) a (GeometricLie.extend (SeparableClosure F) G x).val =
              (GeometricLie.extend (SeparableClosure F) G y).val ↔
            a * twistRationalMap F G (e x) * a⁻¹ = twistRationalMap F G (e y)) ∧
        (y ∈ stable G (SeparableClosure F) x ↔
          ∃ a : GeometricLie.Points (SeparableClosure F) G,
            a * twistRationalMap F G (e x) * a⁻¹ = twistRationalMap F G (e y))

end Langlands.Endoscopy.Tempered
