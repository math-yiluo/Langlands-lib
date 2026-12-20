import Langlands.Endoscopy.Weighted.JordanLogarithm
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.IdentityComponent

/-! # The neutral centralizer of a twisted point and of its logarithm -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u v w

/-- A closed presentation of a subgroup functor by a smooth affine group. -/
def HasSmoothClosedPresentation {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (Z : SubgroupFunctor G) : Prop :=
  ∃ (C : GroupScheme (Spec (CommRingCat.of F))) (c : C ⟶ G),
    Z.IsRepresentedBy c ∧ IsClosedSubgroup c ∧ Smooth C.X.hom ∧ IsAffineHom C.X.hom

/-- Identity of the connected centralizers as subgroup functors. If the Lie
centralizer is connected, all its rational stabilizer points occur. -/
def JordanCentralizerStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    WaldspurgerGroupBound F G →
    ∀ {X : Type v} {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      (B : TwistedSpace (rationalPoints G) X) (i : rationalPoints G →* H) (j : X → H),
      TwistedRealization B i j →
      ∀ (δ ξ : X) (g : rationalPoints G), IsTwistedJordan (residueChar F) B j δ ξ g →
      ∀ α β : Aut G, (∀ x, rationalPoints.map α.asIso.hom x = B.ad ξ x) →
        (∀ x, rationalPoints.map β.asIso.hom x = B.ad δ x) →
      ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (hD : IsConnectedReductive D)
        (k : D ⟶ G), IsConnectedFixed α k →
        letI : IsAffineHom D.X.hom := hD.isAffineHom
        letI := rationalAdjointAction D
        ∀ Y, IsSubgroupLog k g Y →
          let Z := endomorphismFixedSubgroup β.asIso.hom
          let W := Lie.elementCentralizer D Y.toMul
          HasSmoothClosedPresentation Z ∧ HasSmoothClosedPresentation W ∧
          ∀ (A C : GroupScheme (Spec (CommRingCat.of F)))
            [Smooth A.X.hom] [IsAffineHom A.X.hom] [Smooth C.X.hom] [IsAffineHom C.X.hom]
            (a : A ⟶ G) (c : C ⟶ D), Z.IsRepresentedBy a → W.IsRepresentedBy c →
            let f := identityComponentι A ≫ a
            SubgroupFunctor.range f = SubgroupFunctor.range (identityComponentι C ≫ c ≫ k) ∧
            (ConnectedSpace C.X.left → (rationalPoints.map f).range =
              (MulAction.stabilizer (rationalPoints D) Y).map (rationalPoints.map k))

end Langlands.Endoscopy.Weighted
