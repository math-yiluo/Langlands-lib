import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Global.RankinSelberg.ComplexUnequalJacquetConventionReduction
import Langlands.Global.RankinSelberg.RealParameterDeterminant

/-! # Epsilon products for opposite archimedean block swaps -/

noncomputable section

open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open ComplexJacquet (complexCentralSign_pairBlocks)
open RealLocalJacquet (dualBlock realRank_map_dualBlock)

private theorem prod_map_flatMap {α β M : Type*} [Monoid M]
    (xs : List α) (f : α → List β) (g : β → M) :
    ((xs.flatMap f).map g).prod = (xs.map fun x => ((f x).map g).prod).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, ih]

private theorem list_prod_swap {α β M : Type*} [CommMonoid M]
    (xs : List α) (ys : List β) (f : α → β → M) :
    (xs.map fun x => (ys.map (f x)).prod).prod =
      (ys.map fun y => (xs.map fun x => f x y).prod).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.prod_map_mul]

private theorem epsilon_scale_mul_opposite (c z : ℂ) (hz : z ≠ 0)
    (r d : ℕ) (s : ℂ) :
    (c ^ r * z ^ ((d * (r : ℂ)) * (s - 1))) *
        (c ^ r * z ^ ((d * (r : ℂ)) * (-s - 1))) =
      (c ^ 2 * z⁻¹ ^ (2 * d)) ^ r := by
  have hexp : (d * (r : ℂ)) * (s - 1) + (d * (r : ℂ)) * (-s - 1) =
      -(((2 * d) * r : ℕ) : ℂ) := by
    push_cast
    ring
  calc
    _ = (c ^ r * c ^ r) *
        (z ^ ((d * (r : ℂ)) * (s - 1)) * z ^ ((d * (r : ℂ)) * (-s - 1))) := by
      rw [mul_mul_mul_comm]
    _ = (c ^ 2 * z⁻¹ ^ (2 * d)) ^ r := by
      rw [← Complex.cpow_add _ _ hz, hexp, Complex.cpow_neg, Complex.cpow_natCast,
        ← inv_pow, mul_pow, pow_two c, mul_pow, pow_mul (z⁻¹)]

private theorem complex_character_neg_one (d : ComplexCharacterData) :
    (d.character (-1) : ℂ) = (-1 : ℂ) ^ d.weight.natAbs := by
  rw [d.character_eq]
  change (((-1 : ℂ) / (‖(-1 : ℂ)‖ : ℂ)) ^ d.weight) *
    (‖(-1 : ℂ)‖ : ℂ) ^ (2 * d.exponent) = _
  simp [neg_one_zpow_eq_ite, neg_one_pow_eq_ite]

private theorem complex_character_inv_neg_one (d : ComplexCharacterData) :
    (d.inverse.character (-1) : ℂ) = d.character (-1) := by
  rw [complex_character_neg_one d.inverse, complex_character_neg_one d]
  exact congrArg ((-1 : ℂ) ^ ·) (Int.natAbs_neg d.weight)

private theorem complex_epsilon_phase_mul_self (xs : List ComplexCharacterData) :
    (xs.map fun d => Complex.I ^ d.weight.natAbs).prod *
        (xs.map fun d => Complex.I ^ d.weight.natAbs).prod =
      complexCentralSign xs := by
  rw [← List.prod_map_mul]
  unfold complexCentralSign
  congr 1
  apply List.map_congr_left
  intro d _
  rw [← mul_pow, ← pow_two, Complex.I_sq, complex_character_neg_one]

private def complexDeterminant (xs : List ComplexCharacterData) (a : ℂˣ) : ℂˣ :=
  (xs.map fun d => d.character a).prod

private theorem complexDeterminant_pairBlocks (xs ys : List ComplexCharacterData) (a : ℂˣ) :
    complexDeterminant (complexPairBlocks xs ys) a =
      complexDeterminant xs a ^ ys.length * complexDeterminant ys a ^ xs.length := by
  have hmap (x : ComplexCharacterData) :
      complexDeterminant (ys.map x.mul) a =
        x.character a ^ ys.length * complexDeterminant ys a := by
    simp [complexDeterminant, ComplexCharacterData.mul, List.map_map, Function.comp_def,
      List.prod_replicate]
  induction xs with
  | nil => simp [complexPairBlocks, complexDeterminant]
  | cons x xs ih =>
    change complexDeterminant (ys.map x.mul ++ complexPairBlocks xs ys) a = _
    have happ (ds es : List ComplexCharacterData) :
        complexDeterminant (ds ++ es) a = complexDeterminant ds a * complexDeterminant es a :=
      by simp [complexDeterminant, List.prod_append]
    rw [happ, hmap, ih]
    change (x.character a ^ ys.length * complexDeterminant ys a) *
        (complexDeterminant xs a ^ ys.length * complexDeterminant ys a ^ xs.length) =
      (x.character a * complexDeterminant xs a) ^ ys.length *
        complexDeterminant ys a ^ (xs.length + 1)
    rw [mul_pow, pow_succ, mul_mul_mul_comm, mul_comm (complexDeterminant ys a)]

private theorem complexDeterminant_inverse (xs : List ComplexCharacterData) (a : ℂˣ) :
    complexDeterminant (xs.map ComplexCharacterData.inverse) a = (complexDeterminant xs a)⁻¹ := by
  induction xs with
  | nil => simp [complexDeterminant]
  | cons x xs ih =>
    change (x.character a)⁻¹ * complexDeterminant (xs.map ComplexCharacterData.inverse) a =
      (x.character a * complexDeterminant xs a)⁻¹
    rw [ih, mul_inv]

private theorem complex_epsilon_phase_inverse_swap (xs ys : List ComplexCharacterData) :
    ((complexPairBlocks ys (xs.map ComplexCharacterData.inverse)).map
        fun d => Complex.I ^ d.weight.natAbs).prod =
      ((complexPairBlocks xs (ys.map ComplexCharacterData.inverse)).map
        fun d => Complex.I ^ d.weight.natAbs).prod := by
  simp only [complexPairBlocks, prod_map_flatMap, List.map_map, Function.comp_def,
    ComplexCharacterData.mul, ComplexCharacterData.inverse]
  rw [list_prod_swap ys xs]
  congr 1
  apply List.map_congr_left
  intro x _
  congr 1
  apply List.map_congr_left
  intro y _
  congr 1
  rw [← Int.natAbs_neg (x.weight + -y.weight)]
  congr 1
  omega

private theorem coe_complexDeterminant (xs : List ComplexCharacterData) (a : ℂˣ) :
    (complexDeterminant xs a : ℂ) = (xs.map fun d => (d.character a : ℂ)).prod := by
  change Units.coeHom ℂ _ = _
  rw [complexDeterminant, map_list_prod, List.map_map]
  rfl

/-- The two complex epsilon factors at opposite spectral differences multiply to the
tensor determinant at `-1`, divided by the product of the two Haar scaling factors. -/
theorem complex_pairEpsilon_mul_opposite (xs ys : List ComplexCharacterData) (a : ℂˣ) (s : ℂ) :
    (complexParameterSystem.pairEpsilon xs (ys.map complexParameterSystem.dual) a s : ℂ) *
      (complexParameterSystem.pairEpsilon ys (xs.map complexParameterSystem.dual) a (-s) : ℂ) =
      (complexCentralSign xs ^ ys.length * complexCentralSign ys ^ xs.length) *
        ((‖(a : ℂ)‖ : ℂ) ^ 2)⁻¹ ^ (xs.length * ys.length) := by
  let ds := complexPairBlocks xs (ys.map ComplexCharacterData.inverse)
  let es := complexPairBlocks ys (xs.map ComplexCharacterData.inverse)
  let c : ℂ := ‖(a : ℂ)‖
  let n := xs.length * ys.length
  have hc : c ≠ 0 := by
    change (‖(a : ℂ)‖ : ℂ) ≠ 0
    exact_mod_cast norm_ne_zero_iff.mpr a.ne_zero
  have hd : ds.length = n := by simp [ds, n, length_complexPairBlocks]
  have he : es.length = n := by simp [es, n, length_complexPairBlocks, mul_comm]
  have hdet : (complexDeterminant ds a : ℂ) * (complexDeterminant es a : ℂ) = 1 := by
    rw [← Units.val_mul]
    simp only [ds, es, complexDeterminant_pairBlocks, List.length_map, complexDeterminant_inverse]
    let X := complexDeterminant xs a ^ ys.length
    let Y := complexDeterminant ys a ^ xs.length
    rw [inv_pow, inv_pow]
    change (↑(X * Y⁻¹ * (Y * X⁻¹)) : ℂ) = 1
    rw [← mul_assoc, inv_mul_cancel_right, mul_inv_cancel, Units.val_one]
  have hsign : complexCentralSign ds = complexCentralSign xs ^ ys.length *
      complexCentralSign ys ^ xs.length := by
    have hi : complexCentralSign (ys.map ComplexCharacterData.inverse) = complexCentralSign ys := by
      simp only [complexCentralSign, List.map_map, Function.comp_def, complex_character_inv_neg_one]
    simp only [ds, complexCentralSign_pairBlocks, List.length_map, hi]
  have hphase : (es.map fun d => Complex.I ^ d.weight.natAbs).prod =
      (ds.map fun d => Complex.I ^ d.weight.natAbs).prod :=
    complex_epsilon_phase_inverse_swap xs ys
  change (complexEpsilon ds a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) s : ℂ) *
    (complexEpsilon es a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) (-s) : ℂ) = _
  rw [coe_complexEpsilon, coe_complexEpsilon, hd, he, ← coe_complexDeterminant,
    ← coe_complexDeterminant, hphase]
  let p := (ds.map fun d => Complex.I ^ d.weight.natAbs).prod
  calc
    _ = (complexDeterminant ds a : ℂ) * (complexDeterminant es a : ℂ) * (p * p) *
        ((c ^ n * c ^ ((2 * (n : ℂ)) * (s - 1))) *
          (c ^ n * c ^ ((2 * (n : ℂ)) * (-s - 1)))) := by
      dsimp only [p, ds, es, c]
      ac_rfl
    _ = _ := by
      have hsc :
          (c ^ n * c ^ ((2 * (n : ℂ)) * (s - 1))) *
              (c ^ n * c ^ ((2 * (n : ℂ)) * (-s - 1))) =
            (c ^ 2 * c⁻¹ ^ (2 * 2)) ^ n := by
        simpa only [Nat.cast_ofNat] using epsilon_scale_mul_opposite c c hc n 2 s
      rw [hdet, one_mul, complex_epsilon_phase_mul_self, hsign, hsc]
      have hscale : c ^ 2 * c⁻¹ ^ (2 * 2) = (c ^ 2)⁻¹ := by
        norm_num1
        field_simp
      rw [hscale]

private theorem real_block_phase_sq (x : RealBlock) :
    (x.standardEpsilon : ℂ) * (x.standardEpsilon : ℂ) = x.determinant (-1) := by
  cases x with
  | character d =>
    rw [RealBlock.coe_standardEpsilon_character, ← mul_pow, ← pow_two, Complex.I_sq,
      RealBlock.coe_determinant_character, d.character_eq]
    simp
  | induced d =>
    have h : realToComplex (-1) = -1 := by
      apply Units.ext
      simp [realToComplex]
    rw [RealBlock.coe_standardEpsilon_induced, ← mul_pow, ← pow_two, Complex.I_sq,
      RealBlock.coe_determinant_induced, h, complex_character_neg_one, pow_succ]
    simp [mul_comm]

private theorem real_tensor_phase_swap (x y : RealBlock) :
    ((y.tensor (dualBlock x)).map fun d => (d.standardEpsilon : ℂ)).prod =
      ((x.tensor (dualBlock y)).map fun d => (d.standardEpsilon : ℂ)).prod := by
  cases x with
  | character d =>
    cases y with
    | character e =>
      simp [RealBlock.tensor, dualBlock, RealBlock.coe_standardEpsilon_character,
        RealCharacterData.mul, RealCharacterData.inverse, add_comm]
    | induced e =>
      simp [RealBlock.tensor, dualBlock, RealBlock.coe_standardEpsilon_induced,
        ComplexCharacterData.twistReal, ComplexCharacterData.inverse]
  | induced d =>
    cases y with
    | character e =>
      simp [RealBlock.tensor, dualBlock, RealBlock.coe_standardEpsilon_induced,
        ComplexCharacterData.twistReal, ComplexCharacterData.inverse]
    | induced e =>
      have h : (e.weight + -d.weight).natAbs = (d.weight + -e.weight).natAbs := by
        rw [← Int.natAbs_neg (d.weight + -e.weight)]
        congr 1
        omega
      simp only [RealBlock.tensor, dualBlock, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, RealBlock.coe_standardEpsilon_induced, ComplexCharacterData.mul,
        ComplexCharacterData.inverse, ComplexCharacterData.conj, neg_neg, h]
      rw [add_comm e.weight d.weight]

private theorem real_epsilon_phase_dual_swap (xs ys : List RealBlock) :
    ((realPairBlocks ys (xs.map dualBlock)).map fun d => (d.standardEpsilon : ℂ)).prod =
      ((realPairBlocks xs (ys.map dualBlock)).map fun d => (d.standardEpsilon : ℂ)).prod := by
  simp only [realPairBlocks, prod_map_flatMap, List.map_map, Function.comp_def]
  rw [list_prod_swap ys xs]
  congr 1
  apply List.map_congr_left
  intro x _
  congr 1
  apply List.map_congr_left
  intro y _
  exact real_tensor_phase_swap x y

private theorem coe_realDeterminant (xs : List RealBlock) (a : ℝˣ) :
    (RealJacquet.determinant xs a : ℂ) = (xs.map fun d => (d.determinant a : ℂ)).prod := by
  change Units.coeHom ℂ _ = _
  rw [RealJacquet.determinant, map_list_prod, List.map_map]
  rfl

private theorem real_epsilon_phase_mul_self (xs : List RealBlock) :
    (xs.map fun d => (d.standardEpsilon : ℂ)).prod *
        (xs.map fun d => (d.standardEpsilon : ℂ)).prod =
      RealJacquet.determinant xs (-1) := by
  rw [← List.prod_map_mul, coe_realDeterminant]
  congr 1
  exact List.map_congr_left fun d _ => real_block_phase_sq d

private theorem real_block_determinant_dual (x : RealBlock) (a : ℝˣ) :
    (dualBlock x).determinant a = (x.determinant a)⁻¹ := by
  cases x with
  | character d => rfl
  | induced d =>
    change realSign a * (d.character (realToComplex a))⁻¹ =
      (realSign a * d.character (realToComplex a))⁻¹
    have hs := RealJacquet.realSign_sq a
    rw [pow_two] at hs
    rw [mul_inv, inv_eq_of_mul_eq_one_right hs]

private theorem real_determinant_dual (xs : List RealBlock) (a : ℝˣ) :
    RealJacquet.determinant (xs.map dualBlock) a = (RealJacquet.determinant xs a)⁻¹ := by
  induction xs with
  | nil => simp [RealJacquet.determinant]
  | cons x xs ih =>
    change (dualBlock x).determinant a * RealJacquet.determinant (xs.map dualBlock) a =
      (x.determinant a * RealJacquet.determinant xs a)⁻¹
    rw [real_block_determinant_dual, ih, mul_inv]

private theorem real_determinant_dual_neg_one (xs : List RealBlock) :
    RealJacquet.determinant (xs.map dualBlock) (-1) = RealJacquet.determinant xs (-1) := by
  have hblock (x : RealBlock) : x.determinant (-1) * x.determinant (-1) = 1 := by
    rw [← RealJacquet.block_determinant_neg, neg_neg]
    cases x with
    | character d => exact map_one d.character
    | induced d => simp [RealBlock.determinant, ComplexCharacterData.realInducedDeterminant,
        realToComplex, Units.ext_iff]
  unfold RealJacquet.determinant
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact (real_block_determinant_dual x (-1)).trans (inv_eq_of_mul_eq_one_right (hblock x))

/-- The two real epsilon factors at opposite spectral differences multiply to the
tensor determinant at `-1`, divided by the product of the two Haar scaling factors. -/
theorem real_pairEpsilon_mul_opposite (xs ys : List RealBlock) (a : ℝˣ) (s : ℂ) :
    (realParameterSystem.pairEpsilon xs (ys.map realParameterSystem.dual) a s : ℂ) *
      (realParameterSystem.pairEpsilon ys (xs.map realParameterSystem.dual) a (-s) : ℂ) =
      ((RealJacquet.determinant xs (-1) : ℂ) ^ realRank ys *
        (RealJacquet.determinant ys (-1) : ℂ) ^ realRank xs) *
        ((NNReal.sqrt ‖(a : ℝ)‖₊ : ℂ) ^ 2)⁻¹ ^ (realRank xs * realRank ys) := by
  let ds := realPairBlocks xs (ys.map dualBlock)
  let es := realPairBlocks ys (xs.map dualBlock)
  let c : ℝ≥0 := NNReal.sqrt ‖(a : ℝ)‖₊
  let z : ℂ := ((|(a : ℝ)| : ℝ) : ℂ)
  let n := realRank xs * realRank ys
  have hc : 0 < c := NNReal.sqrt_pos.mpr (nnnorm_pos.mpr a.ne_zero)
  have hz : z ≠ 0 := by
    change ((|(a : ℝ)| : ℝ) : ℂ) ≠ 0
    exact_mod_cast abs_ne_zero.mpr a.ne_zero
  have hsquare : (c : ℂ) ^ 2 = z := by
    change (((NNReal.sqrt ‖(a : ℝ)‖₊ : ℝ) : ℂ) ^ 2) = ((|(a : ℝ)| : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, coe_nnnorm, Real.norm_eq_abs]
  have hd : realRank ds = n := by simp [ds, n, realRank_realPairBlocks, realRank_map_dualBlock]
  have he : realRank es = n := by
    simp [es, n, realRank_realPairBlocks, realRank_map_dualBlock, mul_comm]
  have hdet : (RealJacquet.determinant ds a : ℂ) * (RealJacquet.determinant es a : ℂ) = 1 := by
    rw [← Units.val_mul]
    simp only [ds, es, RealJacquet.determinant_realPairBlocks, realRank_map_dualBlock,
      real_determinant_dual]
    let X := RealJacquet.determinant xs a ^ realRank ys
    let Y := RealJacquet.determinant ys a ^ realRank xs
    rw [inv_pow, inv_pow]
    change (↑(X * Y⁻¹ * (Y * X⁻¹)) : ℂ) = 1
    rw [← mul_assoc, inv_mul_cancel_right, mul_inv_cancel, Units.val_one]
  have hsign : (RealJacquet.determinant ds (-1) : ℂ) =
      (RealJacquet.determinant xs (-1) : ℂ) ^ realRank ys *
        (RealJacquet.determinant ys (-1) : ℂ) ^ realRank xs := by
    simp only [ds, RealJacquet.determinant_realPairBlocks, realRank_map_dualBlock,
      real_determinant_dual_neg_one, Units.val_mul, Units.val_pow_eq_pow_val]
  have hphase : (es.map fun d => (d.standardEpsilon : ℂ)).prod =
      (ds.map fun d => (d.standardEpsilon : ℂ)).prod :=
    real_epsilon_phase_dual_swap xs ys
  change (realEpsilon ds a c hc s : ℂ) * (realEpsilon es a c hc (-s) : ℂ) = _
  rw [coe_realEpsilon, coe_realEpsilon, hd, he, ← coe_realDeterminant,
    ← coe_realDeterminant, hphase]
  let p := (ds.map fun d => (d.standardEpsilon : ℂ)).prod
  calc
    _ = (RealJacquet.determinant ds a : ℂ) * (RealJacquet.determinant es a : ℂ) * (p * p) *
        (((c : ℂ) ^ n * z ^ ((n : ℂ) * (s - 1))) *
          ((c : ℂ) ^ n * z ^ ((n : ℂ) * (-s - 1)))) := by
      dsimp only [p, z]
      ac_rfl
    _ = _ := by
      have hsc :
          ((c : ℂ) ^ n * z ^ ((n : ℂ) * (s - 1))) *
              ((c : ℂ) ^ n * z ^ ((n : ℂ) * (-s - 1))) =
            ((c : ℂ) ^ 2 * z⁻¹ ^ 2) ^ n := by
        simpa only [Nat.cast_one, one_mul, mul_one] using
          epsilon_scale_mul_opposite (c : ℂ) z hz n 1 s
      have hscale : (c : ℂ) ^ 2 * z⁻¹ ^ 2 = ((c : ℂ) ^ 2)⁻¹ := by
        rw [hsquare, pow_two, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      rw [hdet, one_mul, real_epsilon_phase_mul_self, hsign, hsc, hscale]

end Langlands.NormalizedIntertwining.Archimedean
