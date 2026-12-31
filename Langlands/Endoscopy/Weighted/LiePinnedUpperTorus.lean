import Langlands.Endoscopy.Weighted.ShiftedTorusSquare
import Langlands.Endoscopy.Weighted.LiePinnedSplitting
import Langlands.Endoscopy.Weighted.ScalarCocharacterPoints
import Langlands.Endoscopy.Weighted.DiagramWeylChangeIdentities
import Langlands.Geometry.Building.RootPointLieFieldExtension

/-! # Pinning the cocharacters of the upper Lie stabilizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard ConnectedCentreDatum GeometricLie RationalLie StableOrbit
open LieTorusTwist LieLatticePoints Multiplicative GaloisPointComparison
open GroupScheme.TorusPointsTensorGalois DiagramWeylChange
open scoped _root_.CategoryTheory.MonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3800

namespace LiePinnedSplitting
variable {F L K : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
  {M : DiagramPinned F K} {U : LieTorusTwist M.datum (L ≃ₐ[F] L)}
  {X : Space M.group} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (P : LiePinnedSplitting M U X T)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)

/-- The geometric cocharacters of the stabilizer in the splitting coordinates. -/
def upperCoord : M.datum.Y ≃+ cocharacterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) :=
  extendIdentification T P.coord.split P.coord.ident K

private theorem pin_value (z : Kˣ) (y : M.datum.Y) :
    MulAut.conj P.splitting.g (P.splitting.e.symm
      (ScalarPoints.atUnit F K T (P.upperCoord y) z)).val =
    Lie.affineBaseChangeEquiv F K M.group K
      (((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm z ≫
        (CommGroupScheme.groupHom y).hom.hom) ≫ M.pin.toSplitPinning.inclusion.hom.hom) := by
  let a := P.coord.point P.splitting
  let v := ScalarPoints.atUnit F K T (P.upperCoord y) z
  let t := a.symm (P.splitting.e.symm v)
  obtain ⟨b, hb, he⟩ := P.pinned t
  change MulAut.conj P.splitting.g (a (a.symm (P.splitting.e.symm v))).val = _ at hb
  rw [MulEquiv.apply_symm_apply] at hb
  refine hb.trans ?_
  congr 2
  apply M.pin.isSplitTorus.point_ext_characters
  intro χ
  have h := he χ
  have ht : coords _ _ U.pinned.weights t = coords _ _ U.weights
      (U.chart T (lieSplitOver T P.coord.split K) P.upperCoord v) := by
    simp only [t, a, LieTorusTwist.Coordinates.point, MulEquiv.symm_trans_apply,
      MulEquiv.symm_symm, MulEquiv.apply_symm_apply, upperCoord]
  rw [ht, show v = _ from ScalarPoints.atUnit_tensor (T := T) (P.upperCoord y) z,
    U.chart_tmul] at h
  have hv : Lie.characterValue χ b = Lie.characterValue χ
      ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm z ≫
        (CommGroupScheme.groupHom y).hom.hom) := by
    rw [h, CoordinateWeights.characterValue_cocharacter]
    erw [M.pin.isRootDatum.1]
    exact congrArg (· ^ latticePairing _ χ y) ((Gm.algebraPointsEquiv
      (R := CommRingCat.of K) K).apply_symm_apply z).symm
  exact (Gm.affinePointsEquiv _).injective hv

private theorem coeff_comp {G : GroupScheme (Spec (CommRingCat.of F))}
    (f : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ (𝔹).obj G)
    (t : rationalPoints (Gm (Spec (CommRingCat.of K))).toGrp) :
    baseChangeCoeffEquiv F K G (t ≫ f.hom.hom) =
      Lie.affineBaseChangeEquiv F K G K
        (rationalCoeffEquiv K (Gm (Spec (CommRingCat.of K))).toGrp t ≫ f.hom.hom) := by
  rw [← affineBaseChangeEquiv_rationalCoeffEquiv, ← rationalPoints.map_apply,
    rationalCoeffEquiv_map, affinePointsTarget_apply]

variable [IsAlgClosure F K]

private theorem conj_square {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom ((𝔹).obj G).X.hom]
    (a b : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ (𝔹).obj G)
    (g : Points K G)
    (h : ∀ t : Lie.AffinePoints (Gm (Spec (CommRingCat.of K))).toGrp K,
      MulAut.conj g (Lie.affineBaseChangeEquiv F K G K (t ≫ a.hom.hom)) =
        Lie.affineBaseChangeEquiv F K G K (t ≫ b.hom.hom)) :
    a ≫ (((𝔹).obj G).innerIso (sectionOver K g)).hom = b := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : Smooth (Gm (Spec (CommRingCat.of K))).toGrp.X.hom := isSplitTorus_gm.smooth
  have : IsReduced (Gm (Spec (CommRingCat.of K))).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (Gm (Spec (CommRingCat.of K))).toGrp.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro t
  apply (baseChangeCoeffEquiv F K G).injective
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, GroupScheme.constantPoint_self,
    sectionOver_eq, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, coeff_comp, coeff_comp]
  exact h _

private theorem conj_cocharacter {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom ((𝔹).obj G).X.hom] (u : T.toGrp ⟶ G)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (b : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ (𝔹).obj G)
    (g : Points K G)
    (h : ∀ z : Kˣ, MulAut.conj g (ScalarPoints.atUnit F K T ν z ≫ u.hom.hom) =
      Lie.affineBaseChangeEquiv F K G K
        ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm z ≫ b.hom.hom)) :
    CommGroupScheme.groupHom ν ≫ (𝔹).map u ≫
      (((𝔹).obj G).innerIso (sectionOver K g)).hom = b := by
  rw [← Category.assoc]
  apply conj_square
  intro t
  specialize h (Gm.algebraPointsEquiv (R := CommRingCat.of K) K t)
  rw [ScalarPoints.atUnit_apply, MulEquiv.symm_apply_apply] at h
  rw [Grp.comp_hom_hom, ← Category.assoc, affineBaseChangeEquiv_comp_baseChange]
  exact h

variable
  {d : LieOrbitFactor (Points K M.group) (extend K M.group X) (Points K T.toGrp)}
  (A : ShiftedClass.UpperTorus T d) (hd : d.e = P.splitting.e)

include hd in
/-- Conjugation by the splitting element realizes the pinning on every
geometric cocharacter of the upper torus. -/
theorem upper_square (y : M.datum.Y) :
    CommGroupScheme.groupHom (P.upperCoord y) ≫ (𝔹).map A.u ≫
      (((𝔹).obj M.group).innerIso (sectionOver K P.splitting.g)).hom =
    CommGroupScheme.groupHom y ≫ (𝔹).map M.pin.inclusion := by
  have : IsAffineHom ((𝔹).obj M.group).X.hom := M.pin.isConnectedReductive.isAffineHom
  apply conj_cocharacter
  intro z
  rw [A.coord, hd, Grp.comp_hom_hom, ← Category.assoc]
  exact P.pin_value z y

end LiePinnedSplitting
end Langlands.Endoscopy.Weighted
