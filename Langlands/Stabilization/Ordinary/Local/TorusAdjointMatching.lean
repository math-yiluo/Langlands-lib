import Langlands.Stabilization.Ordinary.Local.AdjointTwistComparison
import Langlands.GroupScheme.Torus.MaximalBaseChangeStatement

/-! # Isomorphisms matching the transferred maximal tori -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- The classes in the image torus agree exactly when an isomorphism over the
base field identifies the torus embeddings and is inner in the chosen coordinates. -/
def TorusAdjointMatchingStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (T D : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (p : T.toGrp ⟶ D.toGrp) (d : D.toGrp ⟶ A),
    IsMaximalTorus i → IsMaximalTorus d → Surjective p.hom.hom.left → p ≫ d = i ≫ q →
    let R := CommAlgCat.of F K
    let B := GroupScheme.baseChange (baseMap F K)
    ∀ (z w : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints D.toGrp R))
      (a b : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (A.affinePoints R)),
      (∀ σ, affinePointsTarget D.toGrp d R (z.val σ) = a.val σ) →
      (∀ σ, affinePointsTarget D.toGrp d R (w.val σ) = b.val σ) →
      ∀ (H J : GroupScheme (Spec (CommRingCat.of F))) (e : B.obj H ≅ B.obj G)
        (l : B.obj J ≅ B.obj G) (j : T.toGrp ⟶ H) (k : T.toGrp ⟶ J),
        IsAdjointTwist F K hq a H e → IsAdjointTwist F K hq b J l →
        B.map j ≫ e.hom = B.map i → B.map k ≫ l.hom = B.map i →
        (Quotient.mk (TwistedConjugacy.cohomologySetoid _ _) z = Quotient.mk _ w ↔
          ∃ (f : H ≅ J) (t : A.affinePoints R), j ≫ f.hom = k ∧
            ∀ x : H.affinePoints R, twistChart F K l (H.affinePointsTarget f.hom R x) =
              hq.innerAction.act t (twistChart F K e x))

end Langlands.Stabilization.Ordinary.Local
