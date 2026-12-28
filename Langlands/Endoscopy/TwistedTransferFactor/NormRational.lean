import Langlands.Endoscopy.TwistedTransferFactor.NormQuotient

/-! # Rational points on the norm quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SplittingFrame

universe u
set_option backward.isDefEq.respectTransparency false

/-- The geometric fibres are twist classes. A class is rational precisely when its
image descends to a unique point of the quotient over the ground field. -/
def NormRationalStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))}, IsTorus T.toGrp →
    ∀ (θ : T ≅ T) (p : T ⟶ U), IsNormProjection θ p →
      Function.Surjective (normPoint K p) ∧
      (∀ t t', normPoint K p t = normPoint K p t' ↔ TwistEquivalent K θ t t') ∧
      ∀ t, RationalModuloTwist K θ t ↔
        ∃! d : Lie.AffinePoints U.toGrp F, rationalBaseChangePoint F K U d = normPoint K p t

end Langlands.Endoscopy.TwistedTransferFactor
