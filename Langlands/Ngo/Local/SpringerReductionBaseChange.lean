import Langlands.Ngo.Local.AffineSpringer
import Langlands.AlgebraicGeometry.IndSchemePresentation.Reduction
import Langlands.AlgebraicGeometry.IndSchemePresentation.BaseChangeStatement
import Langlands.AlgebraicGeometry.PointTopology.RingPointBaseChange

/-! # Comparison of the reduction of a Springer model after scalar extension -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2000000 in
/-- A projective model with a reduction and a functorial comparison gives
the geometric reduction by base change, compatibly on all affine tests. -/
def SpringerReductionBaseChangeStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
    (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G) (a : DiscParameter K p)
    {F : CommAlgCat.{u} k ⥤ Type (u+1)}
    (N : IndSchemePresentation (k := CommRingCat.of k) F), N.Projective →
    ∀ U : N.Reduction,
      let D := SmoothNormalizer.res (CommAlgCat.of (CommRingCat.of k) K)
      ∀ ι : D ⋙ F ≅ (affineSpringer p b ε a).toFunctor,
        ∃ (M : IndSchemePresentation (affineSpringer p b ε a).toFunctor)
          (R : M.Reduction) (e : ringBaseChange k K U.X ≅ R.X),
          M.Projective ∧ (∀ n, Nonempty (M.X n ≅ ringBaseChange k K (N.X n))) ∧
          ∀ (A : CommAlgCat.{u} K)
            (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ ringBaseChange k K U.X)
            (y : (algSpec (CommRingCat.of k)).obj (op (D.obj A)) ⟶ U.X),
            x.left ≫ pullback.fst U.X.hom (Spec.algebraMap k K) = y.left →
              R.points A (x ≫ e.hom) = ι.hom.app A (U.points (D.obj A) y)

end Langlands.Ngo.Local
