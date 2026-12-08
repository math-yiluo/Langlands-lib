import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviComplexStandard
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviWeightBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedDiscreteProductPresentation
import Langlands.Representation.Archimedean.ComplexSwapJacquetDecay
import Langlands.Representation.Archimedean.RealCharacterCrossing

/-! # The standard modules as coefficient blocks -/

noncomputable section

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator Manifold ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem rpow_le_height_pow {x H : ℝ} (hx : 0 < x)
    (hH : 1 ≤ H) (h : x ≤ H) (hi : x⁻¹ ≤ H) (t : ℝ) :
    x ^ t ≤ H ^ ⌈|t|⌉₊ := by
  by_cases ht : 0 ≤ t
  · calc
      x ^ t ≤ H ^ t := Real.rpow_le_rpow hx.le h ht
      _ ≤ H ^ ⌈|t|⌉₊ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hH ((le_abs_self t).trans (Nat.le_ceil _))
  · calc
      x ^ t = x⁻¹ ^ (-t) := by rw [← Real.rpow_neg_eq_inv_rpow, neg_neg]
      _ ≤ H ^ (-t) := Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hi (by linarith)
      _ ≤ H ^ ⌈|t|⌉₊ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hH ((neg_le_abs t).trans (Nat.le_ceil _))

private theorem principalSeries_unitHeight_bound {F : Type} [RCLike F] {n : ℕ}
    {χ : ℕ → Fˣ → ℂ} {e : ℕ → ℝ} (hχ : ∀ i x, ‖χ i x‖ = ‖(x : F)‖ ^ (e i))
    {f : Langlands.GeneralLinear n F → ℂ} (hf : f ∈ principalSeries F n χ) :
    ∃ (C : ℝ) (N : ℕ), ∀ g, ‖f g‖ ≤ C * unitHeight g ^ N := by
  let t (i : Fin n) : ℝ := e i + (Module.finrank ℝ F : ℝ) * (((n : ℝ) - 1) / 2 - i.val)
  let N := ∑ i : Fin n, ⌈|t i|⌉₊
  have hnorm (a : Fin n → Fˣ) :
      ‖principalSeriesCharacter F n χ a‖ = ∏ i : Fin n, ‖(a i : F)‖ ^ t i := by
    rw [principalSeriesCharacter, norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hpos : 0 < ‖(a i : F)‖ := norm_pos_iff.mpr (a i).ne_zero
    rw [norm_mul, hχ, Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hpos _),
      ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    simp [t, Complex.div_ofNat_re]
  obtain ⟨B, hB, hKB⟩ := exists_norm_unitaryCompact_le (F := F) n
  obtain ⟨C, hC⟩ := ((isCompact_unitaryCompact_set F n).image hf.1.continuous.norm).bddAbove
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨1, Subgroup.one_mem _, rfl⟩)
  refine ⟨C * B ^ N, N, fun g => ?_⟩
  obtain ⟨a, u, k, hk, hg⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  let H := B * unitHeight g
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hB (one_le_unitHeight g)
  have hdiag (i : Fin n) : ‖(a i : F)‖ ≤ H := by
    have hb := norm_iwasawaDiagonal_le a (k := k) u.prop i
    rw [← hg] at hb
    exact hb.trans ((mul_le_mul (norm_val_le_unitHeight g) (hKB k⁻¹ (inv_mem hk))
      (norm_nonneg _) (zero_le_one.trans (one_le_unitHeight g))).trans_eq (mul_comm _ _))
  have hinv (i : Fin n) : ‖(a i : F)‖⁻¹ ≤ H := by
    have hb := norm_inv_iwasawaDiagonal_le a (k := k) u.prop i
    rw [← hg, norm_inv] at hb
    exact hb.trans (mul_le_mul (hKB k hk) (norm_inv_le_unitHeight g)
      (norm_nonneg _) (zero_le_one.trans hB))
  have hbound : ‖principalSeriesCharacter F n χ a‖ ≤ H ^ N := by
    dsimp only [N]
    rw [hnorm, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun i _ => rpow_le_height_pow (norm_pos_iff.mpr (a i).ne_zero) hH (hdiag i) (hinv i) _)
  have heval : f g = principalSeriesCharacter F n χ a * f k := by
    rw [hg]
    exact hf.2 a u k
  rw [heval, norm_mul]
  calc
    _ ≤ H ^ N * C := mul_le_mul hbound (hC ⟨k, hk, rfl⟩) (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans hH) _)
    _ = _ := by dsimp only [H]; rw [mul_pow]; ring

private theorem norm_complexPositionCharacter :
    ∀ (ds : List ComplexCharacterData) (i : ℕ) (z : ℂˣ),
      ‖complexPositionCharacter ds i z‖ =
        ‖(z : ℂ)‖ ^ (2 * ((ds[i]?).map (fun d => d.exponent.re)).getD 0)
  | [], _, _ => by simp [complexPositionCharacter]
  | d :: _, 0, z => ComplexSwapJacquet.norm_character d z
  | _ :: ds, i + 1, z => norm_complexPositionCharacter ds i z

/-- The smooth complex standard module as a coefficient block, including rank zero. -/
def complexStandardModuleBlock (n : ℕ) (ds : List ComplexCharacterData) : Block ℂ n where
  space := complexStandardModule n ds
  smooth _ hf := hf.1
  translate g _ hf := rightTranslation_mem_principalSeries _ hf g
  derivative X _ hf := rightDerivative_mem_principalSeries _ hf X
  moderateGrowth _ hf := principalSeries_unitHeight_bound (norm_complexPositionCharacter ds) hf

/-- The Levi shape determined by the ranks of the real parameter blocks. -/
def realStandardShape {n : ℕ} (ds : List RealBlock) (hr : realRank ds = n) :
    BlockShape n where
  length := ds.length
  size i := (ds.get i).rank
  positive := RealCartanBlockLayout.blockSizes_pos ds.get
  sum_eq := by
    rw [← RealCartanBlockLayout.realRank_ofFn ds.get, List.ofFn_get, hr]

/-- The diagonal Levi shape for the complex parameter characters. -/
def complexStandardShape {n : ℕ} (ds : List ComplexCharacterData) (hr : ds.length = n) :
    BlockShape n where
  length := ds.length
  size _ := 1
  positive _ := Nat.one_pos
  sum_eq := by simpa

/-- The singleton standard modules for the real parameter blocks. -/
def realStandardFactors {n : ℕ} (ds : List RealBlock) (hr : realRank ds = n) :
    Blocks ℝ (realStandardShape ds hr) :=
  fun i => realStandardBlock (ds.get i).rank [ds.get i]

/-- The singleton standard modules for the complex parameter characters. -/
def complexStandardFactors {n : ℕ} (ds : List ComplexCharacterData) (hr : ds.length = n) :
    Blocks ℂ (complexStandardShape ds hr) :=
  fun i => complexStandardBlock 1 [ds.get i] Nat.one_pos rfl

/-- A real singleton standard block is irreducible and has its defining parameter
when the induced character weights are positive. -/
theorem realStandardFactor_parameter (x : RealBlock)
    (hw : ∀ d : ComplexCharacterData, RealBlock.induced d ∈ [x] → 0 < d.weight) :
    (realStandardBlock x.rank [x]).IsIrreducibleAdmissible ∧
      IsRealLanglandsParameter (realStandardBlock x.rank [x]) [x] :=
  ⟨isIrreducibleAdmissible_realStandardBlock_singleton x,
    isRealLanglandsParameter_realStandardBlock_singleton x
      (fun d hd => hw d (List.mem_singleton.mpr hd.symm))⟩

/-- A real standard block is the normalized induction of its singleton standard blocks. -/
theorem realStandardBlock_isProductPresentation {n : ℕ} (ds : List RealBlock)
    (hr : realRank ds = n)
    (hw : ∀ d : ComplexCharacterData, RealBlock.induced d ∈ ds → 0 < d.weight) :
    IsProductPresentation (realStandardBlock n ds) (realStandardShape ds hr)
      (realStandardFactors ds hr) 0 := by
  have hsing (i : Fin ds.length) := realStandardFactor_parameter (ds.get i)
    (fun d hd => hw d ((List.mem_singleton.mp hd).symm ▸ List.get_mem ds i))
  have hds : ds = LeviTensor.realTwistedList ds.get 0 := calc
    ds = List.ofFn ds.get := (List.ofFn_get ds).symm
    _ = _ := by
      apply congrArg (List.ofFn (n := ds.length))
      funext i
      cases ds.get i with
      | character d =>
        simp [RealComplexTwist.realBlockComplexTwist, RealCharacterCrossing.charData_eta]
      | induced d =>
        simp [RealComplexTwist.realBlockComplexTwist, characterOfParams_eta]
  obtain ⟨e, he⟩ := LeviTensor.exists_realInducedEquiv (realStandardFactors ds hr) 0 ds.get
    (fun i => (hsing i).1) (fun i => (hsing i).2) ds hds
  exact ⟨e.symm.toLinearMap, LeviTensor.symm_mem_coefficientIntertwiners e he,
    e.symm.bijective⟩

/-- A complex standard block is the normalized induction of its singleton standard blocks. -/
theorem complexStandardModuleBlock_isProductPresentation {n : ℕ} (ds : List ComplexCharacterData)
    (hr : ds.length = n) :
    IsProductPresentation (complexStandardModuleBlock n ds) (complexStandardShape ds hr)
      (complexStandardFactors ds hr) 0 := by
  have hds : ds = LeviTensor.complexTwistedList ds.get 0 := by
    simp [LeviTensor.complexTwistedList, characterOfParams_eta]
  obtain ⟨e, he⟩ := LeviTensor.exists_complexInducedEquiv
    (complexStandardFactors ds hr) 0 ds.get
    (fun i => isIrreducibleAdmissible_complexStandardBlock_singleton (ds.get i))
    (fun i => isComplexLanglandsParameter_complexStandardBlock_singleton (ds.get i)) ds hds
  exact ⟨e.symm.toLinearMap, LeviTensor.symm_mem_coefficientIntertwiners e he,
    e.symm.bijective⟩

end Langlands.NormalizedIntertwining.Archimedean
