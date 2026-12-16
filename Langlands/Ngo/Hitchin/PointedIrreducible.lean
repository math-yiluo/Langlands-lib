import Langlands.Ngo.Hitchin.PointEvaluation
import Langlands.Ngo.Hitchin.Curve
import Langlands.Ngo.Hitchin.PointedEvaluation

/-! # The pointed Hitchin base in degree greater than twice the genus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

universe u

namespace Langlands.Ngo.Hitchin

/-- The evaluation in the pointed square is evaluation of sections at the mark. -/
theorem evaluateAtMark_left {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
    (a : Parameter X C A) (x : B ⟶ X.left) (hx : x ≫ X.hom = 𝟙 B) :
    (evaluateAtMark X a (Over.homMk x hx)).left = pointEvaluation X x hx a := rfl

/-- Ngô, Lemma 5.3.2. The pointed base of the universal family is smooth and
geometrically irreducible over the field. The toral and characteristic bundles
are given by split presentations and the regular open meets every fibre. -/
def PointedIrreducibleStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (D : LineBundle X.left), 2 * (Curve.genus X : ℤ) < Curve.degree X D →
    ∀ (T C : Over X.left), HasSplitPresentation D T → HasSplitPresentation D C →
    ∀ (π : T ⟶ C), Surjective π.left →
    ∀ (rs : C.left.Opens), Surjective (rs.ι ≫ C.hom) →
    ∀ (A : Over (Spec (CommRingCat.of k)))
      (e : (schemeYoneda (Spec (CommRingCat.of k))).obj A ≅ base X C)
      (x : Spec (CommRingCat.of k) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _),
      let a := evaluation X e
      let p := forgetLift X rs a π (fixedMark X (Over.homMk x hx) A) ≫ A.hom
      Smooth p ∧ GeometricallyIrreducible p

end Langlands.Ngo.Hitchin
