import Langlands.Endoscopy.Weighted.EllipticLiftCenters
import Langlands.Endoscopy.Weighted.DiagramTorus

/-! # Finiteness of the elliptic lifts by root equations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

/-- A root of the induced neutral centralizer is the restriction of an ambient
root whose orbit norm has the centralizer sign. Squaring allows either sign.
The two pinned actions agree on the centre of the induced group. -/
structure LiftRootEquations {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
    {X : EndoscopicLifts (DualTorus D)} (P : PlacedInduction D Γ X) where
  period : D.I → ℕ
  positive : ∀ α, 0 < period α
  returns : ∀ α, (P.θ.val.indexEquiv ^ period α) α = α
  restriction : ∀ q (i : (P.Gs q).datum.I), ∃ α : D.I,
    (P.Gs q).placement.characters (D.datum.coroot α) = (P.Gs q).datum.datum.coroot i ∧
    ∀ z : X.fixedM, QuotientGroup.mk (X.s * z.val) = q.val →
      ((X.s * z.val) (.ofAdd (diagramNorm (D := D) P.θ.val (period α) (D.datum.coroot α)))) ^ 2 = 1
  agreement : ∀ q, (P.Gs q).AgreesOnCenter P.M'

/-- For either version of induction, every lift has a representative in the
initial fixed endoscopic centre after removing the base parameter. Only
finitely many classes in the entire lift coset are elliptic. -/
def EllipticLiftFinitenessStatement (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] : Prop :=
  ∀ (X : EndoscopicLifts (DualTorus D)) (P : PlacedInduction D Γ X),
    X.StandardLevis → (P.Twisted ∨ P.Ordinary) → LiftRootEquations P →
    (∀ q : X.toLiftCoset.Lift, ∃ z : X.fixedM, z.val ∈ X.M' ∧
      QuotientGroup.mk (X.s * z.val) = q.val) ∧ Finite X.inducedElliptic

end Langlands.Endoscopy.Weighted
