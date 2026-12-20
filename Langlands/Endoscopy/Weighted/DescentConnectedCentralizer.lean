import Langlands.Endoscopy.Weighted.JordanCentralizer
import Langlands.Endoscopy.Weighted.RegularToralStabilizer
import Langlands.GroupScheme.InnerAutomorphism

/-! # The connected centralizer at a descended representative -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

open LocalDuality GeometricLie

universe v w t s

/-- Transport the rational points of the algebraic identity component
from a matching representative to its descended conjugate. The intersection
on the right takes place inside the ambient group. -/
def DescentConnectedCentralizerStatement : Prop :=
  ∀ (F K : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    WaldspurgerGroupBound F G →
    ∀ {X : Type v} {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      (B : TwistedSpace (rationalPoints G) X) (i : rationalPoints G →* H) (j : X → H),
      TwistedRealization B i j →
      ∀ (δ ξ : X) (g u : rationalPoints G),
      IsTwistedJordan (residueChar F) B j (B.conj g δ) ξ u →
      ∀ α β : Aut G, (∀ x, rationalPoints.map α.asIso.hom x = B.ad ξ x) →
        (∀ x, rationalPoints.map β.asIso.hom x = B.ad δ x) →
      ∀ (A : GroupScheme (Spec (CommRingCat.of F))) [Smooth A.X.hom] [IsAffineHom A.X.hom]
        (a : A ⟶ G), (endomorphismFixedSubgroup β.asIso.hom).IsRepresentedBy a →
      ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (hD : IsConnectedReductive D)
        (k : D ⟶ G), IsConnectedFixed α k →
        letI : IsAffineHom D.X.hom := hD.isAffineHom
        letI : Smooth D.X.hom := hD.smooth
        ∀ (p : GaloisPinningData F K D) (x : ToralPoint (pinningDatum p) K), ToralRegular x →
        ∀ Y ∈ stableToralClass p x, IsSubgroupLog k u Y →
        ∀ {R : Type t} [Group R] {S : Type s} (E : TwistedSpace R S)
          (e : rationalPoints G →* R) (l : X → S), Function.Injective l →
          (∀ r z, E.conj (e r) (l z) = l (B.conj r z)) →
          let C := (rationalPoints.map (identityComponentι A ≫ a)).range.map e
          let N := (rationalPoints.map k).range.map e
          C.map (MulAut.conj (e g)⁻¹).toMonoidHom = E.centralizer (l (B.conj g δ)) ⊓ N

end Langlands.Endoscopy.Weighted
