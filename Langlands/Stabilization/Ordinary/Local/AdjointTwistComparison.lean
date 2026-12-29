import Langlands.Stabilization.Ordinary.Local.AdjointCocycleForm

/-! # Comparison of two inner forms with a specified conjugating element -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- The geometric identification on points in `IsAdjointTwist`. -/
noncomputable def twistChart (F K : Type u) [Field F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} (e : baseChanged F K H ≅ baseChanged F K G)
    (h : H.affinePoints (CommAlgCat.of F K)) : G.affinePoints (CommAlgCat.of F K) :=
  baseChangeCoeffEquiv F K G (rationalPoints.map e.hom ((baseChangeCoeffEquiv F K H).symm h))

/-- Given a cohomology between the cocycles, the corresponding geometric
comparison descends over the base field and induces the prescribed inner action. -/
def AdjointTwistComparisonStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (a b : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (A.affinePoints (CommAlgCat.of F K)))
    (H J : GroupScheme (Spec (CommRingCat.of F)))
    (e : baseChanged F K H ≅ baseChanged F K G) (d : baseChanged F K J ≅ baseChanged F K G),
    IsAdjointTwist F K hq a H e → IsAdjointTwist F K hq b J d →
    ∀ t : A.affinePoints (CommAlgCat.of F K), (∀ σ, t * a.val σ = b.val σ * σ • t) →
      ∃ f : H ≅ J, ∀ h : H.affinePoints (CommAlgCat.of F K),
        twistChart F K d (H.affinePointsTarget f.hom (CommAlgCat.of F K) h) =
          hq.innerAction.act t (twistChart F K e h)

end Langlands.Stabilization.Ordinary.Local
