import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Representation.Smooth.RenardCentralCharacterProof

/-! # Large balanced determinant exponents on the covered equal-block Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hr : 0 < r)
  (σ : CentralTwoCocycle (GeneralLinear (r + r) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The two exponents `-s/2` and `s/2` on the equal-block Levi. -/
def kpBalancedExponents (s : ℝ) : Fin (Shahidi.twoBlocks r r hr hr).length → ℝ :=
  Fin.cons (-s / 2) (Fin.cons (s / 2) finZeroElim)

include hn in
set_option maxHeartbeats 600000 in
/-- Some positive balanced twist of any irreducible admissible datum on the equal-block
covered Levi induces a representation with unbounded coefficients. -/
theorem exists_pos_not_isUnitarizable_kpBalancedTwist :
    letI := D.topology
    let B := Shahidi.twoBlocks r r hr hr
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (A : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B),
      A.obj.IsIrreducible → A.obj.IsAdmissible →
      ∃ s : ℝ, 0 < s ∧ ¬ IsUnitarizable
        (((kpNormalizedInduction σ D hn ε B).obj
          ((coveredLeviBlockRealPowerTwist B σ D ε (kpBalancedExponents hr s)).obj A)).obj.representation) := by
  let := D.topology
  let := D.isTopologicalGroup
  let : T2Space (GeneralLinear (r + r) F) := LocalFieldTopology.generalLinear_t2Space F (r + r)
  let : LocallyCompactSpace (GeneralLinear (r + r) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (r + r)
  let : TotallyDisconnectedSpace (GeneralLinear (r + r) F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + r)
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : SigmaCompactSpace σ.Extension := kpExtension_sigmaCompactSpace σ D hn
  intro B ε A hi ha
  let T := kpParabolicTriple σ D hn B
  let : LocallyCompactSpace (leviPreimage B σ) := T.closed_M.locallyCompactSpace
  let : SigmaCompactSpace (leviPreimage B σ) := T.closed_M.sigmaCompactSpace
  obtain ⟨ω, hω⟩ := (Renard.Smooth.centralCharacter.{u, v, v} (leviPreimage B σ)
    (Subgroup.center (leviPreimage B σ)) le_rfl).1 A.obj A.obj.representation A.obj.isSmooth hi
  let L := LocalFieldData.ofInstances F
  let a : Fin B.length → Fˣ := Fin.cons L.uniformizerUnit (Fin.cons 1 finZeroElim)
  let q := coveredLeviBlockProjection B σ
  obtain ⟨x, hx⟩ := coveredLeviBlockProjection_surjective σ B (B.blockScalarLevi F a)
  have hxc : q x ∈ Subgroup.center (B.Levi F) := by
    rw [show q x = _ from hx, Subgroup.center_pi, Subgroup.mem_pi]
    intro i _
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨a i, rfl⟩
  let z : Subgroup.center (leviPreimage B σ) :=
    ⟨x ^ n, pow_mem_center_of_coveredLeviBlockProjection_mem_center σ B x hxc⟩
  have hzq : q z.val = B.blockScalarLevi F (a ^ n) := by
    change q (x ^ n) = _
    rw [map_pow, show q x = _ from hx, map_pow]
  have hzp : projection σ z.val.val = B.blockScalar F (a ^ n) := by
    rw [← leviEmbedding_coveredLeviBlockProjection B σ z.val, hzq]
    rfl
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  have hcard : (1 : ℝ) < (L.residueCardinality : ℝ) := by exact_mod_cast L.residueCardinality_gt_one
  have hπabs : L.normalizedAbs (L.uniformizerUnit : F) < 1 := by
    rw [L.uniformizerUnit_val, L.normalizedAbs_uniformizer, zpow_neg_one]
    exact (inv_lt_one_of_one_lt₀ hcard)
  have hπ : LocalField.residueNormalizedAbsoluteValue F (L.uniformizerUnit : F) =
      L.normalizedAbs (L.uniformizerUnit : F) := by
    have ho : FML.ord F (L.uniformizerUnit : F) = (L.ord (L.uniformizerUnit : F) : WithTop ℤ) :=
      FML.ord_of_ne_zero F L.uniformizerUnit.ne_zero
    rw [L.normalizedAbs_of_ne_zero L.uniformizerUnit.ne_zero]
    exact LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ho
  have hweak : AllField.GeneralLinear.BlockShape.IsWeaklyContracting B L (a ^ n) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    change ((L.normalizedAbsUnits (L.uniformizerUnit ^ n * (1 ^ n)⁻¹) : ℝ≥0) : ℝ) ≤ 1
    rw [one_pow, inv_one, mul_one, map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow,
      L.normalizedAbsUnits_coe]
    exact (pow_lt_one₀ (L.normalizedAbs_nonneg _) hπabs hn0).le
  have hd0 : determinant (q z.val 0) = L.uniformizerUnit ^ (n * r) := by
    rw [hzq]
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar
      (Fin r) (L.uniformizerUnit ^ n)) = _
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_mul]
  have hd1 : determinant (q z.val 1) = 1 := by
    rw [hzq]
    change determinant (scalar (n := r) ((1 : Fˣ) ^ n)) = 1
    rw [one_pow, map_one, map_one]
  let b := LocalField.residueNormalizedAbsoluteValue F (determinant (q z.val 0) : F)
  have hb : 0 < b := (LocalField.residueNormalizedAbsoluteValue F).pos
    (determinant (q z.val 0)).ne_zero
  have hb1 : b < 1 := by
    change LocalField.residueNormalizedAbsoluteValue F (determinant (q z.val 0) : F) < 1
    rw [hd0, Units.val_pow_eq_pow_val, map_pow, hπ]
    exact pow_lt_one₀ (L.normalizedAbs_nonneg _) hπabs (Nat.mul_ne_zero hn0 hr.ne')
  let d : ℂ := (T.halfModulus z.val : ℂ) * (ω z : ℂ)
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (mul_ne_zero (T.halfModulus z.val).ne_zero (ω z).ne_zero)
  have hbinv : 1 < b⁻¹ := (one_lt_inv₀ hb).mpr hb1
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖d‖) hbinv
  let s : ℝ := 2 * ((k + 1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  let e := kpBalancedExponents hr s
  let χ := coveredLeviBlockRealPowerCharacter B σ e
  let Aₛ := (coveredLeviBlockRealPowerTwist B σ D ε e).obj A
  have hAₛ : Aₛ.obj.IsAdmissible :=
    (isAdmissible_twist_iff χ A.obj.representation
      (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D e)).mpr ha
  have hχ : (χ z.val : ℂ) = ((b ^ (-s / 2) : ℝ) : ℂ) := by
    rw [coe_coveredLeviBlockRealPowerCharacter, Fin.prod_univ_two]
    change (((b ^ (-s / 2) * LocalField.residueNormalizedAbsoluteValue F
      (determinant (q z.val 1) : F) ^ (s / 2)) : ℝ) : ℂ) = _
    rw [hd1, Units.val_one, map_one, Real.one_rpow, mul_one]
  have hexp : b ^ (-s / 2) = (b⁻¹) ^ (k + 1) := by
    rw [show -s / 2 = -((k + 1 : ℕ) : ℝ) by dsimp [s]; ring,
      Real.rpow_neg hb.le, Real.rpow_natCast, inv_pow]
  let c : ℂ := (χ z.val : ℂ) * d
  have hc : 1 < ‖c‖ := by
    change 1 < ‖(χ z.val : ℂ) * d‖
    rw [norm_mul, hχ, hexp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_lt_iff₀ hd).mp (hk.trans_le
      (pow_le_pow_right₀ hbinv.le (Nat.le_succ k)))
  let : A.obj.representation.IsIrreducible := hi
  let : Nontrivial A.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (leviPreimage B σ))
    A.obj.representation.asModule
  obtain ⟨w, hw⟩ := exists_ne (0 : A.obj)
  refine ⟨s, hs, not_isUnitarizable_kpNormalizedInduction_of_blockScalar σ D hn B ε Aₛ hAₛ
    (a ^ n) hweak z.val hzp w hw c hc ?_⟩
  let z₀ : T.M := z.val
  let p := T.sectionM z₀
  change (((trivialRadicalCharacter T).inflation p : ℂ) * (T.halfModulus (T.projection p) : ℂ)) •
    ((χ (T.projection p) : ℂ) • A.obj.representation (T.projection p) w) = c • w
  have hp : T.projection p = z₀ := T.projection_sectionM z₀
  have hθ : (trivialRadicalCharacter T).inflation p = 1 := rfl
  rw [hθ, Units.val_one, one_mul, hp]
  change (T.halfModulus z.val : ℂ) • ((χ z.val : ℂ) • A.obj.representation z.val w) = _
  rw [hω z w, smul_smul, smul_smul]
  congr 1
  change (T.halfModulus z.val : ℂ) * (χ z.val : ℂ) * (ω z : ℂ) =
    (χ z.val : ℂ) * ((T.halfModulus z.val : ℂ) * (ω z : ℂ))
  ac_rfl

end Langlands.KazhdanPatterson
