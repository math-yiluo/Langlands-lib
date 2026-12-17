import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightInterval
import Langlands.Covering.KazhdanPatterson.KPRankTwoCorootPath
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelReflection
import Langlands.Covering.KazhdanPatterson.KPRankTwoCompatibleCutoff
import Langlands.Global.AdelicRelativeSiegelDecomposition
import Langlands.Automorphic.GroupSchemeAmbient
import Langlands.Group.GL.Maps
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices
import Langlands.Automorphic.RankOneDeterminantBand
import Langlands.Global.AdelicGLDeterminantNormOne
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GeneralLinear (affineTorusPoint affinePointsEquiv_comp_diagonalTorus
  diagonalMatrixUnits diagonalMatrixUnits_val torusCoords_affineTorusPoint
  characterValue_characterLatticeEquiv_symm prod_zpow_single_sub)

variable (F : Type) [Field F] [NumberField F]
local notation "𝕜" => CommRingCat.of F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) 𝕜
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "α₀" => Subtype.val (borelRoot F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
local notation "Y" => corootVector D α₀
local notation "T" => StandardParabolicFamily.T 𝓕
local notation "e" => adelicHomeomorph F 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) (Adeles F)
local notation "W" => Langlands.GeneralLinear.permutation 2 F Fin.revPerm

/-- The rational Weyl representative interchanging the two basis vectors. -/
def splitSwap : H := (e).symm (AdelicGL.rational F 2 (W))

theorem splitSwap_mem : splitSwap F ∈ rationalSubgroup F G := by
  rw [splitSwap, adelicHomeomorph_symm_rational]
  exact ⟨_, rfl⟩

theorem splitSwap_diagonal (u : Fin 2 → Ideles F) :
    splitSwap F * (e).symm (δ u) = (e).symm (δ (fun i => u (Fin.rev i))) * splitSwap F := by
  have hw : AdelicGL.rational F 2 (W) =
      Langlands.GeneralLinear.permutation 2 (Adeles F) Fin.revPerm := by
    apply Units.ext
    ext i j
    rw [AdelicGL.rational_apply, Langlands.GeneralLinear.permutation_entry,
      Langlands.GeneralLinear.permutation_entry]
    split_ifs <;> simp
  rw [splitSwap, hw, ← map_mul, ← map_mul]
  congr 1
  apply mul_inv_eq_iff_eq_mul.mp
  apply Units.ext
  ext i j
  rw [Langlands.GeneralLinear.permutation_conjugate_entry]
  simp only [diagonalMatrixUnits_val, Matrix.diagonal_apply, (Fin.revPerm⁻¹).injective.eq_iff]
  rfl

private def torusPoint (u : Fin 2 → Ideles F) : AdelicGroupPoints F (T).toGrp :=
  affineTorusPoint (R := 𝕜) (A := Adeles F) (fun i : ULift (Fin 2) => u i.down)

private theorem torusPoint_matrix (u : Fin 2 → Ideles F) :
    map F (T).toGrp G ι₀ (torusPoint F u) = (e).symm (δ u) := by
  apply (e).injective
  rw [(e).apply_symm_apply]
  change GroupScheme.GeneralLinear.affinePointsEquiv (Fin 2) 𝕜 (CommAlgCat.of F (Adeles F))
    (torusPoint F u ≫ (GroupScheme.GeneralLinear.diagonalTorus (Fin 2) 𝕜).hom.hom) = _
  rw [affinePointsEquiv_comp_diagonalTorus, torusPoint, torusCoords_affineTorusPoint]
  rfl

/-- Logarithm of the idèle norm, in the global normalization. -/
def splitLog (u : Ideles F) : ℝ := Real.log ((IdeleAbsoluteValue.full F u : ℝ≥0) : ℝ)

private theorem torusPoint_log (u : Fin 2 → Ideles F) :
    characterLog F (T).toGrp (torusPoint F u) α₀ = splitLog F (u 0) - splitLog F (u 1) := by
  have hr : α₀ = (splitTorus.characterLatticeEquiv F (ULift (Fin 2))).symm
      (Pi.single ⟨0⟩ 1 - Pi.single ⟨1⟩ 1) := by
    apply (splitTorus.characterLatticeEquiv F (ULift (Fin 2))).injective
    rw [AddEquiv.apply_symm_apply]
    funext i
    rcases i with ⟨i⟩
    rw [← GroupScheme.GeneralLinear.characterCoordEquiv_apply]
    change GroupScheme.GeneralLinear.characterCoordEquiv (Fin 2) F
      (GroupScheme.GeneralLinear.simpleRootCharacter F (N := 2) 0) i = _
    rw [GroupScheme.GeneralLinear.characterCoordEquiv_simpleRootCharacter]
    fin_cases i <;> norm_num [GroupScheme.GeneralLinear.rootCoord,
      GroupScheme.GeneralLinear.adjacentRootPair, Pi.single_apply]
  change Real.log ((IdeleAbsoluteValue.full F (Lie.characterValue α₀ (torusPoint F u)) : ℝ≥0) : ℝ) = _
  rw [hr, characterValue_characterLatticeEquiv_symm, prod_zpow_single_sub, torusPoint,
    torusCoords_affineTorusPoint]
  change splitLog F (u 0 * (u 1)⁻¹) = _
  rw [splitLog, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    NNReal.coe_mul, NNReal.coe_inv, ← div_eq_mul_inv, Real.log_div]
  · rfl
  · exact_mod_cast (IdeleAbsoluteValue.full F (u 0)).ne_zero
  · exact_mod_cast (IdeleAbsoluteValue.full F (u 1)).ne_zero

attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
/-- Height in simple coroot units on the adelic group. -/
def splitHeight : H → ℝ :=
  cutoffCoordinate hi hK hρ α₀ Y
local notation "z" => splitHeight F hK hρ

omit [NumberField F] in
private theorem root_coroot_eval : RealTorusSpace.eval (T) α₀ Y = 2 := by
  have hα := simpleRoots_singleton (𝓕) (borelRoot F) (borelRoot_unique F)
  have hr := simpleRelativeRoots_subset_relativeRoots ι₀ ν₀ (show α₀ ∈ simpleRelativeRoots ι₀ ν₀ by simp [hα])
  rw [corootVector, dite_eq_left hr, eval_eq_pair, (D).pair_root_realCoroot ⟨α₀, hr⟩]

/-- The normalized height increments by half the logarithm of the root norm. -/
theorem cutoffCoordinate_diagonal (u : Fin 2 → Ideles F) (x : H) :
    z ((e).symm (δ u) * x) = (splitLog F (u 0) - splitLog F (u 1)) / 2 + z x := by
  unfold splitHeight
  rw [← torusPoint_matrix, cutoffCoordinate, cutoffCoordinate, root_coroot_eval,
    StandardParabolicFamily.eval_height_torus_mul, torusPoint_log, add_div]

/-- The sum of the heights at the two rational flags of the diagonal torus. -/
def splitWeight (x : H) : ℝ := z x + z (splitSwap F * x)

theorem splitWeight_diagonal (u : Fin 2 → Ideles F) (x : H) :
    splitWeight F hK hρ ((e).symm (δ u) * x) = splitWeight F hK hρ x := by
  rw [splitWeight, splitWeight, ← mul_assoc, splitSwap_diagonal, mul_assoc,
    cutoffCoordinate_diagonal, cutoffCoordinate_diagonal]
  change _ + ((splitLog F (u 1) - splitLog F (u 0)) / 2 + z (splitSwap F * x)) = _
  ring

theorem continuous_splitWeight : Continuous (splitWeight F hK hρ) := by
  have hz : Continuous (z) := continuous_cutoffCoordinate hi hK hρ α₀ Y
  exact hz.add (hz.comp (continuous_const.mul continuous_id))

open Langlands.Global.PositiveRealTorus Langlands.Global.AdelicBlockDeterminantCharacter
local notation "N" => AdelicGL.determinantNormOne F 2

/-- The section of the logarithmic norm used in the first coordinate. -/
def splitIdele (t : ℝ) : Ideles F := IdeleAbsoluteValue.normSection F (PositiveRealTorus.expUnit t)

theorem splitLog_splitIdele (t : ℝ) : splitLog F (splitIdele F t) = t := by
  rw [splitLog, splitIdele, IdeleAbsoluteValue.full_normSection, PositiveRealTorus.log_expUnit]

theorem continuous_splitIdele : Continuous (splitIdele F) :=
  (IdeleAbsoluteValue.normSection F).continuous.comp PositiveRealTorus.continuous_expUnit

theorem splitIdele_neg (t : ℝ) : splitIdele F (-t) = (splitIdele F t)⁻¹ := by
  rw [splitIdele, splitIdele, ← map_inv]
  congr 1
  apply Units.ext
  apply NNReal.eq
  rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, PositiveRealTorus.coe_expUnit,
    PositiveRealTorus.coe_expUnit, Real.exp_neg]

theorem splitIdele_add (t s : ℝ) : splitIdele F (t + s) = splitIdele F t * splitIdele F s := by
  rw [splitIdele, splitIdele, splitIdele, ← map_mul]
  congr 1
  apply Units.ext
  apply NNReal.eq
  rw [PositiveRealTorus.coe_expUnit, Units.val_mul, NNReal.coe_mul, PositiveRealTorus.coe_expUnit, PositiveRealTorus.coe_expUnit, Real.exp_add]

theorem continuous_idele_diagonal : Continuous (δ) := by
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous fun u : Fin 2 → Ideles F => Matrix.diagonal fun i => (u i : Adeles F)
    exact (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_diagonal
  · change Continuous fun u : Fin 2 → Ideles F => Matrix.diagonal fun i => (((u i)⁻¹ : Ideles F) : Adeles F)
    exact (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i)).matrix_diagonal

theorem determinantNorm_idele_diagonal (u : Fin 2 → Ideles F) :
    determinantNorm F 2 (δ u) = IdeleAbsoluteValue.full F (u 0) * IdeleAbsoluteValue.full F (u 1) := by
  have hd : Matrix.GeneralLinearGroup.det (δ u) = ∏ i, u i := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, diagonalMatrixUnits_val, Matrix.det_diagonal]
  change IdeleAbsoluteValue.full F (Matrix.GeneralLinearGroup.det (δ u)) = _
  rw [hd, Fin.prod_univ_two, map_mul]

/-- The coroot line, with the first idèle of norm `exp t` and the second its inverse. -/
def splitAxis (t : ℝ) : N :=
  ⟨δ ![splitIdele F t, splitIdele F (-t)], by
    change determinantNorm F 2 _ = 1
    rw [determinantNorm_idele_diagonal, splitIdele_neg]
    exact (map_mul (IdeleAbsoluteValue.full F) (splitIdele F t) (splitIdele F t)⁻¹).symm.trans
      (by rw [mul_inv_cancel, map_one])⟩

theorem continuous_splitAxis : Continuous (splitAxis F) := by
  refine Continuous.subtype_mk ((continuous_idele_diagonal F).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact continuous_splitIdele F
  · exact (continuous_splitIdele F).comp continuous_neg

theorem splitAxis_add (t s : ℝ) : splitAxis F (t+s) = splitAxis F t * splitAxis F s := by
  apply Subtype.ext
  simp only [splitAxis, Subgroup.coe_mul, ← map_mul]
  congr 1
  funext i
  fin_cases i
  · exact splitIdele_add F t s
  · change splitIdele F (-(t+s)) = splitIdele F (-t) * splitIdele F (-s)
    rw [neg_add, splitIdele_add]

theorem splitHeight_axis (t : ℝ) (x : H) :
    z ((e).symm (splitAxis F t).val * x) = t + z x := by
  unfold splitAxis
  rw [cutoffCoordinate_diagonal]
  change (splitLog F (splitIdele F t) - splitLog F (splitIdele F (-t))) / 2 + _ = _
  rw [splitLog_splitIdele, splitLog_splitIdele]
  ring

theorem splitHeight_swap_axis (t : ℝ) (x : H) :
    z (splitSwap F * ((e).symm (splitAxis F t).val * x)) = -t + z (splitSwap F * x) := by
  have hw : splitWeight F hK hρ ((e).symm (splitAxis F t).val * x) = splitWeight F hK hρ x :=
    splitWeight_diagonal F hK hρ _ x
  rw [splitWeight, splitWeight, splitHeight_axis] at hw
  linarith

/-- Exact length of the ordinary height cutoff along the determinant-one diagonal. -/
theorem splitAxis_interval {C : Set H} (hC : IsCompact C) :
    ∀ᶠ R : ℝ in atTop, ∀ x ∈ C,
      {t | (e).symm (splitAxis F t).val * x ∈ HeightCutoff hi hK hρ α₀ Y R} =
        Icc (z (splitSwap F * x) - R) (R - z x) ∧
      volume.real {t | (e).symm (splitAxis F t).val * x ∈ HeightCutoff hi hK hρ α₀ Y R} =
        2 * R - splitWeight F hK hρ x := by
  have hα := simpleRoots_singleton (𝓕) (borelRoot F) (borelRoot_unique F)
  obtain ⟨c,hc⟩ := exists_commonCuspHeight hG hi (𝓕).generic hK hρ Y (corootRay_positive D α₀ hα)
  have hY : 0 < RealTorusSpace.eval (T) α₀ Y := by rw [root_coroot_eval]; norm_num
  exact heightCutoff_split_interval hi hK hρ α₀ Y hα hY hc hC (splitSwap_mem F)
    ((e).symm.continuous.comp (continuous_subtype_val.comp (continuous_splitAxis F)))
    (splitHeight_axis F hK hρ) (splitHeight_swap_axis F hK hρ)

end Langlands.KazhdanPatterson.RankTwoMoments
