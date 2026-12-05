import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding
import Langlands.Geometry.Building.TameDescent.WeilRestrictionAdjunction
import Langlands.Geometry.Building.TameDescent.WeilRestrictionGaloisFixedPointsProof
import Langlands.GroupScheme.Reductive.ArtinianCentrality
import Langlands.GroupScheme.Reductive.RationalPointDensityProof
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # The Weil unit and evaluation in tame building descent -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

private theorem affinePointsBaseChange_symm_comp
    (F K R : Type u) [Field F] [Field K] [Algebra F K] [CommRing R]
    [Algebra F R] [Algebra K R] [IsScalarTower F K R]
    {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (p : (baseChanged F K G).affinePoints (CommAlgCat.of K R)) :
    (affinePointsBaseChangeMulEquiv F K R H).symm
        (p ≫ ((GroupScheme.baseChange (baseMap F K)).map f).hom.hom) =
      (affinePointsBaseChangeMulEquiv F K R G).symm p ≫ f.hom.hom := by
  apply Over.OverMorphism.ext
  simp only [affinePointsBaseChangeMulEquiv_symm_left, Over.comp_left]
  change (p.left ≫ ((Over.pullback (baseMap F K)).map f.hom.hom).left) ≫
    pullback.fst H.X.hom (baseMap F K) = _
  simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]

section WeilUnit

variable (F l : Type u) [Field F] [Field l] [Algebra F l] [FiniteDimensional F l]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

local instance affineOfAffineHom : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

/-- A homomorphism inducing the scalar-extension map on rational points is the Weil unit. -/
theorem eq_weilUnit_of_rationalPoints [Infinite F] (hG : IsConnectedReductive G)
    (c : G ⟶ weilRestriction F l (baseChanged F l G))
    (hc : ∀ x : rationalPoints G,
      weilRationalPointsEquiv F l (baseChanged F l G) (rationalPoints.map c x) =
        rationalExtend F l G x) :
    c = AffineWeil.unit F l G := by
  let : Smooth G.X.hom := hG.smooth
  let : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ G.X.hom
  apply Grp.hom_ext
  apply hom_ext_of_denseRationalPoints (reductiveRationalPointDensity F G hG)
  intro x
  apply (weilRationalPointsEquiv F l (baseChanged F l G)).injective
  exact (hc x).trans (WeilGaloisFixedPoints.rationalPointsEquiv_unit F l G x).symm

/-- Extending the unit and then evaluating gives the identity of the base-changed group. -/
theorem baseChange_weilUnit_comp_evaluation [Infinite F] (hG : IsConnectedReductive G) :
    (GroupScheme.baseChange (baseMap F l)).map (AffineWeil.unit F l G) ≫
      weilEvaluation F l (baseChanged F l G) = 𝟙 _ := by
  let Gl := baseChanged F l G
  let f : (GroupScheme.baseChange (baseMap F l)).obj G ⟶ Gl := 𝟙 Gl
  have hunit : weilLiftHom F l Gl f = AffineWeil.unit F l G := by
    apply eq_weilUnit_of_rationalPoints F l G hG
    intro x
    rw [weilRationalPointsEquiv_weilLiftHom]
    simp only [f, rationalPoints.map_apply, Grp.id_hom_hom]
    exact Category.comp_id _
  rw [← hunit]
  exact weilLiftHom_evaluation F l Gl f

variable (K : Type u) [Field K] [Algebra F K]

private theorem baseChange_weilUnit_commute_on_affineTests
    {Z : GroupScheme (Spec (CommRingCat.of K))} {iZ : Z ⟶ baseChanged F K G}
    (hi : IsCentral iZ) (R : CommAlgCat.{u} (CommRingCat.of K))
    (z : Z.affinePoints R)
    (x : (baseChanged F K (weilRestriction F l (baseChanged F l G))).affinePoints R) :
    Commute ((z ≫ iZ.hom.hom) ≫
      ((GroupScheme.baseChange (baseMap F K)).map (AffineWeil.unit F l G)).hom.hom) x := by
  let H := weilRestriction F l (baseChanged F l G)
  let GK := baseChanged F K G
  let : Algebra F R := Algebra.compHom R (algebraMap F K)
  let : IsScalarTower F K R := IsScalarTower.of_algebraMap_eq' rfl
  let a : R →ₐ[F] l ⊗[F] R := Algebra.TensorProduct.includeRight
  let : Algebra K (l ⊗[F] R) := (a.toRingHom.comp (algebraMap K R)).toAlgebra
  let : IsScalarTower F K (l ⊗[F] R) := IsScalarTower.of_algebraMap_eq fun r =>
    (a.commutes r).symm
  let b : R →ₐ[K] l ⊗[F] R := { a.toRingHom with commutes' := fun _ => rfl }
  let eG := affinePointsBaseChangeMulEquiv F K R G
  let eH := (affinePointsBaseChangeMulEquiv F K R H).symm.trans
    (AffineWeil.unitGroundPointsEquiv F l G (CommAlgCat.of F R))
  let eT := affinePointsBaseChangeMulEquiv F K (l ⊗[F] R) G
  have hunit (p : GK.affinePoints R) :
      eH (p ≫ ((GroupScheme.baseChange (baseMap F K)).map
        (AffineWeil.unit F l G)).hom.hom) =
        G.affinePointMap (CommAlgCat.ofHom a) (eG.symm p) := by
    change AffineWeil.unitGroundPointsEquiv F l G (CommAlgCat.of F R)
      ((affinePointsBaseChangeMulEquiv F K R H).symm
        (p ≫ ((GroupScheme.baseChange (baseMap F K)).map
          (AffineWeil.unit F l G)).hom.hom)) = _
    rw [affinePointsBaseChange_symm_comp, ← affinePointsTarget_apply,
      AffineWeil.unitGroundPointsEquiv_unit]
    rfl
  have hscalar : eT (G.affinePointMap (CommAlgCat.ofHom a) (eG.symm (z ≫ iZ.hom.hom))) =
      GK.affinePointMap (CommAlgCat.ofHom b) (z ≫ iZ.hom.hom) := by
    have hb : b.restrictScalars F = a := AlgHom.ext fun _ => rfl
    rw [← hb, ← affinePointsBaseChangeMulEquiv_naturality, MulEquiv.apply_symm_apply]
  have hcentral : GK.affinePointMap (CommAlgCat.ofHom b) (z ≫ iZ.hom.hom) ∈
      (center GK).carrier _ := by
    rw [affinePointMap_apply, ← Category.assoc]
    exact hi _ _
  apply eH.injective
  simp only [map_mul, hunit]
  apply eT.injective
  simp only [map_mul, hscalar]
  exact (commute_of_mem_center hcentral (eT (eH x))).eq

/-- Over every scalar extension, the Weil unit carries a split central torus to the centre.
The universal pair is tested over its affine coordinate algebra. -/
theorem isCentralSplitToriCentral_baseChange_weilUnit :
    IsCentralSplitToriCentral
      ((GroupScheme.baseChange (baseMap F K)).map (AffineWeil.unit F l G)) := by
  intro Z iZ hs hi
  let H := baseChanged F K (weilRestriction F l (baseChanged F l G))
  let T := Z.toGrp.X ⊗ H.X
  let : IsAffineHom Z.toGrp.X.hom := hs.1.isAffineHom
  let : IsAffineHom H.X.hom := inferInstanceAs (IsAffineHom
    (baseChanged F K (weilRestriction F l (baseChanged F l G))).X.hom)
  let : IsAffine T.left := isAffine_of_isAffineHom T.hom
  let R := CommAlgCat.of K (AffineCoordinateRing K T)
  let e : (algSpec (CommRingCat.of K)).obj (op R) ≅ T := (affineSchemeOverIso K T).symm
  let z : GroupScheme.affinePoints Z.toGrp R := e.hom ≫ fst Z.toGrp.X H.X
  let x : H.affinePoints R := e.hom ≫ snd Z.toGrp.X H.X
  apply ArtinianCentrality.isCentral_of_universal_commute
  apply (cancel_epi e.hom).mp
  simpa only [MonObj.comp_mul, Grp.comp_hom_hom, Category.assoc, z, x] using
    (baseChange_weilUnit_commute_on_affineTests F l G K hi R z x).eq

end WeilUnit

end Langlands.Geometry.Building
