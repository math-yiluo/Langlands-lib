import Langlands.Endoscopy.LocalDuality.InnerFormTwistStatement
import Langlands.GroupScheme.Adjoint.InnerAction

/-! # Realizing an adjoint cocycle by a connected reductive form -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- In the geometric coordinates of `e`, the action on the form is the
coefficient action followed by the inner action of the adjoint cocycle. -/
def IsAdjointTwist (F K : Type u) [Field F] [Field K] [Algebra F K]
    {G A : GroupScheme (Spec (CommRingCat.of F))} {q : G ⟶ A} (hq : IsAdjointQuotient q)
    (a : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (A.affinePoints (CommAlgCat.of F K)))
    (H : GroupScheme (Spec (CommRingCat.of F))) (e : baseChanged F K H ≅ baseChanged F K G) : Prop :=
  let φ := fun h : H.affinePoints (CommAlgCat.of F K) =>
    baseChangeCoeffEquiv F K G (rationalPoints.map e.hom ((baseChangeCoeffEquiv F K H).symm h))
  ∀ (σ : K ≃ₐ[F] K) (h : H.affinePoints (CommAlgCat.of F K)),
    φ (σ • h) = hq.innerAction.act (a.val σ) (σ • φ h)

/-- A locally constant cocycle in the adjoint quotient determines a reductive
form with a specified geometric identification. -/
def AdjointCocycleFormStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (a : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (A.affinePoints (CommAlgCat.of F K))),
    IsLocallyConstant a.val →
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (e : baseChanged F K H ≅ baseChanged F K G),
      IsConnectedReductive H ∧ IsAdjointTwist F K hq a H e

end Langlands.Stabilization.Ordinary.Local
