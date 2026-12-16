import Langlands.Ngo.Hitchin.PointEvaluation
import Langlands.Ngo.Hitchin.Curve
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-! # Geometry of evaluation of a positive weighted bundle

Ngô, Lemma 4.7.2 and the argument of Lemma 5.3.2. Evaluate the universal
section at a fixed rational point of the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

/-- At degree greater than twice the genus the evaluation morphism at a
rational mark is smooth, surjective and has geometrically irreducible fibres. -/
def PointEvaluationStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (D : LineBundle X.left), 2 * (Curve.genus X : ℤ) < Curve.degree X D →
    ∀ (C : Over X.left), HasSplitPresentation D C →
    ∀ (A : Over (Spec (CommRingCat.of k)))
      (e : (schemeYoneda (Spec (CommRingCat.of k))).obj A ≅ base X C)
      (x : Spec (CommRingCat.of k) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _),
      let ev := pointEvaluation X x hx (evaluation X e)
      Smooth ev ∧ Surjective ev ∧ GeometricallyIrreducible ev

end Langlands.Ngo.Hitchin
