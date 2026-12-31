import Langlands.Stabilization.Ordinary.Local.AdjointTwistComparison
import Langlands.GroupScheme.Torus.MaximalBaseChangeStatement

/-! # Inner actions on a pair in coordinates matching a maximal torus -/

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Endoscopy
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.Local

universe u

/-- The Galois action of a twist and the comparison between two twists are inner
on the Levi, with conjugators in the marked torus lifting the ambient adjoint points. -/
def TorusLeviInnerStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G A : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ A) (hq : IsAdjointQuotient q)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (M : GroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ M) (m : M ⟶ G), IsMaximalTorus (i ≫ m) → Mono m.hom.hom →
    let R := CommAlgCat.of F K
    let B := GroupScheme.baseChange (baseMap F K)
    let u := affinePointsTarget T.toGrp i R
    let v := affinePointsTarget T.toGrp (i ≫ m ≫ q) R
    ∀ (H N : GroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ N) (n : N ⟶ H)
      (e : B.obj H ≅ B.obj G) (c : B.obj N ≅ B.obj M),
      B.map n ≫ e.hom = c.hom ≫ B.map m → B.map j ≫ c.hom = B.map i →
      (∀ a : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (A.affinePoints R),
        IsAdjointTwist F K hq a H e → ∀ σ : K ≃ₐ[F] K,
        ∃ x, v x = a.val σ ∧ ∀ y : N.affinePoints R,
          twistChart F K c (σ • y) = u x * (σ • twistChart F K c y) * (u x)⁻¹) ∧
      ∀ (J L : GroupScheme (Spec (CommRingCat.of F))) (k : T.toGrp ⟶ L) (l : L ⟶ J)
        (e' : B.obj J ≅ B.obj G) (c' : B.obj L ≅ B.obj M),
        B.map l ≫ e'.hom = c'.hom ≫ B.map m → B.map k ≫ c'.hom = B.map i →
        ∀ (f : H ≅ J) (g : N ≅ L), n ≫ f.hom = g.hom ≫ l → j ≫ g.hom = k →
        ∀ z : A.affinePoints R, (∀ y : H.affinePoints R,
          twistChart F K e' (H.affinePointsTarget f.hom R y) =
            hq.innerAction.act z (twistChart F K e y)) →
        ∃ x, v x = z ∧ ∀ y : N.affinePoints R,
          twistChart F K c' (N.affinePointsTarget g.hom R y) =
            u x * twistChart F K c y * (u x)⁻¹

end Langlands.Stabilization.Ordinary.Local
