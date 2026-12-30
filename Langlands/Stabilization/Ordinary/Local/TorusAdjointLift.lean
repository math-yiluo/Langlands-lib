import Langlands.Stabilization.Ordinary.Local.AdjointCocycleForm
import Langlands.GroupScheme.Torus.MaximalBaseChangeStatement

/-! # Recovering a torus cocycle from an inner twist -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- Adjoint points fixing a maximal torus pointwise lift uniquely to any closed
commutative subgroup containing its image. In coordinates matching rational embeddings this
recovers the entire cocycle, including its local constancy. -/
def TorusAdjointLiftStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (T D : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (p : T.toGrp ⟶ D.toGrp) (d : D.toGrp ⟶ A),
    IsMaximalTorus i → IsClosedSubgroup d → p ≫ d = i ≫ q →
    let R := CommAlgCat.of F K
    let B := GroupScheme.baseChange (baseMap F K)
    (∀ t : A.affinePoints R,
      (∀ x, hq.innerAction.act t (affinePointsTarget T.toGrp i R x) =
        affinePointsTarget T.toGrp i R x) →
      ∃! y, affinePointsTarget D.toGrp d R y = t) ∧
    ∀ (a : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (A.affinePoints R)),
      IsLocallyConstant a.val →
      ∀ (H : GroupScheme (Spec (CommRingCat.of F))) (e : B.obj H ≅ B.obj G)
        (j : T.toGrp ⟶ H), IsAdjointTwist F K hq a H e →
        IsMaximalTorus j → B.map j ≫ e.hom = B.map i →
        ∃! z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints D.toGrp R),
          IsLocallyConstant z.val ∧ ∀ σ, affinePointsTarget D.toGrp d R (z.val σ) = a.val σ

end Langlands.Stabilization.Ordinary.Local
