import Langlands.Stabilization.Ordinary.Local.AdjointCocycleForm
import Langlands.GroupScheme.Torus.MaximalBaseChangeStatement

/-! # Transfer of a maximal torus in fixed inner twist coordinates -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- The given identification transfers the whole torus embedding precisely
when the cocycle acts trivially on its geometric points. -/
def AdjointTwistTorusStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (a : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (A.affinePoints (CommAlgCat.of F K)))
    (H : GroupScheme (Spec (CommRingCat.of F))) (e : baseChanged F K H ≅ baseChanged F K G),
    IsAdjointTwist F K hq a H e →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
      IsMaximalTorus (T := T) i →
      let B := GroupScheme.baseChange (baseMap F K)
      let p := affinePointsTarget T.toGrp i (CommAlgCat.of F K)
      (∀ σ x, hq.innerAction.act (a.val σ) (p x) = p x) ↔
        ∃! j : T.toGrp ⟶ H, IsMaximalTorus (T := T) j ∧ B.map j ≫ e.hom = B.map i

end Langlands.Stabilization.Ordinary.Local
