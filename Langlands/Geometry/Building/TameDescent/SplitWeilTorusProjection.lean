import Langlands.Geometry.Building.TameDescent.WeilRestrictionPoints
import Langlands.Geometry.Building.KPLocalCoordinateCharacterCongruence
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.AffineWeilEmbeddingCoordinateMorphism
import Langlands.Geometry.Building.UnramifiedZeroTransport

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building.SplitWeilDepth

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

private theorem map_composite_point {Ω : Type u} [Field Ω]
    {A B C : GroupScheme (Spec (CommRingCat.of Ω))}
    (p : A ⟶ C) (f : A ⟶ B) (g : B ⟶ C)
    (a : rationalPoints A) (b : rationalPoints B) (c : rationalPoints C)
    (hp : p = f ≫ g) (hf : rationalPoints.map f a = b)
    (hg : c = rationalPoints.map g b) : rationalPoints.map p a = c :=
  (congrArg (fun q => rationalPoints.map q a) hp).trans
    ((rationalPoints.map_comp_apply f g a).trans
      ((congrArg (rationalPoints.map g) hf).trans hg.symm))

private theorem projection_extend_of_eq (k L Ω : Type u) [Field k] [Field L] [Field Ω]
    [Algebra k L] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω]
    (W : GroupScheme (Spec (CommRingCat.of k))) (T : GroupScheme (Spec (CommRingCat.of L)))
    (e : baseChanged k L W ⟶ T) (p : baseChanged k Ω W ⟶ baseChanged L Ω T)
    (hp : p = (towerBaseChangeIso k L Ω W).inv ≫
      (GroupScheme.baseChange (baseMap L Ω)).map e) (y : rationalPoints W) :
    rationalPoints.map p (rationalExtend k Ω W y) =
      rationalExtend L Ω T (rationalPoints.map e (rationalExtend k L W y)) := by
  exact map_composite_point (A := baseChanged k Ω W)
    (B := baseChanged L Ω (baseChanged k L W)) (C := baseChanged L Ω T)
    p (towerBaseChangeIso k L Ω W).inv ((GroupScheme.baseChange (baseMap L Ω)).map e)
    (rationalExtend k Ω W y) (rationalExtend L Ω (baseChanged k L W) (rationalExtend k L W y))
    (rationalExtend L Ω T (rationalPoints.map e (rationalExtend k L W y))) hp
    (towerBaseChangeIso_inv_rationalExtend k L Ω W y)
    (rationalExtend_map L Ω e (rationalExtend k L W y))

/-- Projection of the extended Weil point to the factor indexed by `τ` is extension
of its evaluation along `τ`. -/
theorem embedding_projection_extend (k L Ω : Type u) [Field k] [Field L] [Field Ω]
    [Algebra k L] [Algebra k Ω] [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (hs : ∀ x : L, ((minpoly k x).map (algebraMap k Ω)).Splits)
    (T : GroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left]
    [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (τ : L →ₐ[k] Ω)
    (y : rationalPoints (weilRestriction k L T)) :
    rationalPoints.map ((AffineWeil.embeddingProductIso k L Ω hs T).hom ≫
        Pi.π (AffineWeil.embeddingFactor k L Ω T) τ)
        (rationalExtend k Ω (weilRestriction k L T) y) =
      (letI : Algebra L Ω := τ.toRingHom.toAlgebra
       rationalExtend L Ω T (weilRationalPointsEquiv k L T y)) := by
  let : Algebra L Ω := τ.toRingHom.toAlgebra
  let : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq (fun x => (τ.commutes x).symm)
  refine (projection_extend_of_eq k L Ω (weilRestriction k L T) T (weilEvaluation k L T)
    ((AffineWeil.embeddingProductIso k L Ω hs T).hom ≫
      Pi.π (AffineWeil.embeddingFactor k L Ω T) τ) ?_ y).trans
    (congrArg (rationalExtend L Ω T) (weilEvaluation_rationalExtend k L T y))
  exact AffineWeil.embeddingProductIsoOfBijective_hom_π k L Ω
    (Langlands.Algebra.SeparableTensor.embeddingEvaluationStatement k L Ω hs) T τ

end Langlands.Geometry.Building.SplitWeilDepth
