import Langlands.Endoscopy.Weighted.InducedCenterIntersections
import Langlands.Endoscopy.Weighted.LeviCenterProduct

/-! # Ellipticity and connected fixed centres in a family of lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

variable {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

/-- An inclusion with common torus and compatible action on the larger centre. -/
structure PlacedDual.FullRankIn (B A : PlacedDual D Γ) : Prop where
  inclusion : B.LiesIn A
  torus : B.torus = A.torus
  agreement : A.AgreesOnCenter B

/-- Standard Levi presentations in the original and induced dual groups. -/
structure EndoscopicLifts.StandardLevis (X : EndoscopicLifts (DualTorus D)) : Prop where
  original : IsLeviCenterPair D X.fixedM X.fixedG
  induced : ∀ q, IsLeviCenterPair D X.M' (X.induced q)

/-- Untwisted induction, comparing with the Galois fixed centres, in full rank. -/
structure PlacedInduction.Ordinary {X : EndoscopicLifts (DualTorus D)}
    (P : PlacedInduction D Γ X) : Prop where
  twist : P.θ = 1
  G : X.G = X.fixedG
  M : X.M = X.fixedM
  torusM : P.M'.torus = ⊤
  torusG : ∀ q, (P.Gs q).torus = ⊤
  actionM : P.M.AgreesOnCenter P.M'
  actionG : ∀ q, P.G.AgreesOnCenter (P.Gs q)

/-- Identify the neutral translation group from Levi ellipticity and test
ellipticity of a lift on real directions. For ordinary induction also compute
the full fixed Levi centre of the endoscopic group. -/
def EllipticLiftCentersStatement (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] : Prop :=
  (∀ A B : PlacedDual D Γ, B.FullRankIn A → A.fixed ≤ B.fixed) ∧
  ∀ (X : EndoscopicLifts (DualTorus D)) (P : PlacedInduction D Γ X), X.StandardLevis →
    (P.Twisted →
      torusDirections D X.fixedM = torusDirections D X.M' ∧
      dualNeutral D X.fixedM = dualNeutral D X.M' ∧
      (dualNeutral D X.M').relIndex X.M' ≠ 0 ∧
      ∀ q, torusDirections D X.fixedG ≤ torusDirections D (X.induced q) ∧
        (centerIndex X.G (X.induced q) ≠ 0 ↔
          torusDirections D X.fixedG = torusDirections D (X.induced q))) ∧
    (P.Ordinary → X.M ≤ X.M' ∧ ∀ q, X.G ≤ X.induced q ∧ X.M' = X.induced q ⊔ X.M)

end Langlands.Endoscopy.Weighted
