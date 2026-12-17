import Langlands.Ngo.Hitchin.MarkedSplitCameral
import Langlands.Ngo.Hitchin.PointedIrreducible

/-! # A smooth cameral parameter in a dense pointed open -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

universe u

namespace Langlands.Ngo.Hitchin

/-- At degree greater than twice the genus, every nonempty open of smooth
cameral parameters meets the image of every dense open of the pointed scheme
in a rational parameter. Record both the regular value at the fixed mark and
its toral lift. -/
def PointedSmoothLocusStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (D : LineBundle X.left), 2 * (Curve.genus X : ℤ) < Curve.degree X D →
    ∀ (T C : Over X.left), HasSplitPresentation D C →
    ∀ (π : T ⟶ C) [Surjective π.left] (rs : C.left.Opens) [Etale (π.left ∣_ rs)],
      Surjective (rs.ι ≫ C.hom) →
    ∀ (A : Over (Spec (CommRingCat.of k)))
      (e : (schemeYoneda (Spec (CommRingCat.of k))).obj A ≅ base X C)
      (x : Over.mk (𝟙 _) ⟶ X) (V : A.left.Opens), (V : Set A.left).Nonempty →
      (∀ a : Parameter X C (Over.mk (𝟙 (Spec (CommRingCat.of k)))),
        (classify X e a).left (IsLocalRing.closedPoint k) ∈ V →
        Smooth ((cameralCover X π a).hom ≫ (family X _).hom ≫ X.hom)) →
      let c := evaluation X e
      let S := pointedSpace X rs c π x
      let f := forgetLift X rs c π (fixedMark X x A)
      let t := pointedToralLift X rs c π x
      ∀ (U : S.left.Opens), Dense (U : Set S.left) →
        ∃ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S,
          let a := (Over.pullback X.hom).map z ≫ pointedParameter X rs c π x
          z.left (IsLocalRing.closedPoint k) ∈ U ∧
          (classify X e a).left = z.left ≫ f ∧
          (classify X e a).left (IsLocalRing.closedPoint k) ∈ V ∧
          Set.range (mark X x ≫ a.left) ⊆ (rs : Set C.left) ∧
          z.left ≫ t ≫ T.hom = x.left ∧ z.left ≫ t ≫ π.left = mark X x ≫ a.left ∧
          Smooth ((cameralCover X π a).hom ≫ (family X _).hom ≫ X.hom)

end Langlands.Ngo.Hitchin
