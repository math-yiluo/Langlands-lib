import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentCompactCharts
import Langlands.Representation.NormalizedIntertwining.Archimedean.CharacterBlockInduction

/-!
# Character covariance on the adjacent compact charts

For singleton blocks the signed rank-one chart contributes the relative
character exponent and one unit of half modulus.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open BlockShape
open RealSwapLandingRankOne (cotan)
open ComplexUnitary (chartCompact chartRadius chartRadius_pos swapRadial)
open scoped NNReal

variable {n : ℕ} {i j : Fin n}

/-- The determinant character of a real singleton block. -/
def realSingletonChar (d : Fin n → RealCharacterData) (a : Fin n) :
    Langlands.GeneralLinear 1 ℝ →* ℂˣ :=
  (d a).character.toMonoidHom.comp Matrix.GeneralLinearGroup.det

/-- The determinant character of a complex singleton block. -/
def complexSingletonChar (d : Fin n → ComplexCharacterData) (a : Fin n) :
    Langlands.GeneralLinear 1 ℂ →* ℂˣ :=
  (d a).character.toMonoidHom.comp Matrix.GeneralLinearGroup.det

private theorem adj_halfExponent (hij : (j : ℕ) = (i : ℕ) + 1) :
    blockHalfExponent (singletons n).size i - blockHalfExponent (singletons n).size j = 1 := by
  have hstart (a : Fin n) : RealLeviChart.start (singletons n).size a = (a : ℕ) := by
    rw [RealLeviChart.start]
    calc
      _ = ∑ b ∈ Finset.range (a : ℕ), (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [dite_eq_left ((Finset.mem_range.mp hb).trans a.isLt), singletons_size]
      _ = _ := by simp
  rw [blockHalfExponent_eq_rank, blockHalfExponent_eq_rank, hstart i, hstart j,
    hij, singletons_size]
  push_cast
  ring

section Singleton

variable {F : Type} [RCLike F]
  (χ : Fin n → Langlands.GeneralLinear 1 F →* ℂˣ)

private theorem det_scalar_one (t : Fˣ) :
    Matrix.GeneralLinearGroup.det (GeneralLinear.scalar t : Langlands.GeneralLinear 1 F) = t := by
  simp [GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar]

private def singletonWeight (s : Fin n → ℂ) (a : Fin n) (t : Fˣ) : ℂ :=
  (((normalizedAbsUnits F t : ℝ≥0) : ℝ) : ℂ) ^
    (s a + (blockHalfExponent (singletons n).size a : ℂ)) *
    (χ a (GeneralLinear.scalar t) : ℂ)

private theorem characterInducingMultiplier_adjacent (hij : i ≠ j) (s : Fin n → ℂ)
    (a b : Fˣ) :
    characterInducingMultiplier (B := singletons n) χ s
      (singletonLevi F (adjacentDiagonal F i j a b)) =
        singletonWeight χ s i a * singletonWeight χ s j b := by
  classical
  have hpoint (t : Fˣ) :
      normalizedDeterminantAbs F 1 (GeneralLinear.scalar t) = normalizedAbsUnits F t := by
    change normalizedAbsUnits F (Matrix.GeneralLinearGroup.det
      (GeneralLinear.scalar t : Langlands.GeneralLinear 1 F)) = _
    rw [det_scalar_one]
  unfold characterInducingMultiplier inducingCharacter
  rw [← Finset.prod_mul_distrib]
  simp only [singletons_size, singletonLevi_apply, hpoint]
  change (∏ k, singletonWeight χ s k (adjacentDiagonal F i j a b k)) = _
  calc
    _ = ∏ k ∈ ({i, j} : Finset (Fin n)), singletonWeight χ s k (adjacentDiagonal F i j a b k) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro k _ hk
      have hki : k ≠ i := fun h => hk (by simp [h])
      have hkj : k ≠ j := fun h => hk (by simp [h])
      simp [singletonWeight, adjacentDiagonal, hki, hkj]
    _ = _ := by simp [adjacentDiagonal, Finset.prod_insert, hij, hij.symm]

/-- Scalar covariance for a diagonal element in the singleton induction. -/
theorem inducedKFinite_apply_diagonalUnits {π : Blocks F (singletons n)} {s : Fin n → ℂ}
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (χ a g : ℂ) * v.val 1)
    (f : inducedKFinite π s) (t : Fin n → Fˣ) (g : Langlands.GeneralLinear n F) :
    f.val (Iwasawa.diagonalUnits t * g) =
      characterInducingMultiplier χ s (singletonLevi F t) * f.val g := by
  have ht : Iwasawa.diagonalUnits t = (singletons n).leviEmbedding F (singletonLevi F t) := by
    apply Units.ext
    rw [Iwasawa.diagonalUnits_val, leviEmbedding_singletonLevi_val]
  rw [ht, inducedKFinite_character_covariance χ hχ]

private theorem eval_transvection_diagonal {π : Blocks F (singletons n)} {s : Fin n → ℂ}
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (χ a g : ℂ) * v.val 1)
    (hij : i < j) (f : inducedKFinite π s) (c : F) (a b : Fˣ)
    (k g : Langlands.GeneralLinear n F) :
    f.val (Matrix.GeneralLinearGroup.transvection i j hij.ne c *
        (Iwasawa.diagonalUnits (adjacentDiagonal F i j a b) * k) * g) =
      (singletonWeight χ s i a * singletonWeight χ s j b) * f.val (k * g) := by
  have hU : f.val ∈ covariantFunctions π s := f.2.1.2 []
  rw [mul_assoc, hU.1 _ (transvection_mem_singletons_unipotentSubgroup F hij c),
    mul_assoc, inducedKFinite_apply_diagonalUnits χ hχ, characterInducingMultiplier_adjacent χ hij.ne]

end Singleton

private theorem cpow_ofReal_pos {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (r : ℂ) ^ s = Complex.exp (s * (Real.log r : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le,
    mul_comm]

private theorem realSingletonWeight (d : Fin n → RealCharacterData) (s : Fin n → ℂ)
    (a : Fin n) (t : ℝˣ) (ht : 0 < (t : ℝ)) :
    singletonWeight (realSingletonChar d) s a t =
      ((t : ℝ) : ℂ) ^ (s a + (blockHalfExponent (singletons n).size a : ℂ) + (d a).exponent) := by
  have hn : ((normalizedAbsUnits ℝ t : ℝ≥0) : ℝ) = t := by
    simp [Real.norm_eq_abs, abs_of_pos ht]
  rw [singletonWeight, hn]
  change _ * ((d a).character (Matrix.GeneralLinearGroup.det
    (GeneralLinear.scalar t : Langlands.GeneralLinear 1 ℝ)) : ℂ) = _
  rw [det_scalar_one, (d a).character_eq, abs_of_pos ht, div_self ht.ne',
    Complex.ofReal_one, one_pow, one_mul, ← Complex.cpow_add _ _ (by exact_mod_cast ht.ne')]

private theorem complexSingletonWeight_pos (d : Fin n → ComplexCharacterData) (s : Fin n → ℂ)
    (a : Fin n) (t : ℂˣ) {r : ℝ} (ht : (t : ℂ) = r) (hr : 0 < r) :
    singletonWeight (complexSingletonChar d) s a t =
      Complex.exp (2 * (s a + (blockHalfExponent (singletons n).size a : ℂ) +
        (d a).exponent) * (Real.log r : ℂ)) := by
  have hn : ‖(t : ℂ)‖ = r := by rw [ht, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [singletonWeight, normalizedAbsUnits_apply, hn, Complex.finrank_real_complex]
  change _ * ((d a).character (Matrix.GeneralLinearGroup.det
    (GeneralLinear.scalar t : Langlands.GeneralLinear 1 ℂ)) : ℂ) = _
  rw [det_scalar_one, (d a).character_eq, hn, ht, div_self (Complex.ofReal_ne_zero.mpr hr.ne'),
    one_zpow, one_mul, cpow_ofReal_pos (sq_pos_of_pos hr), cpow_ofReal_pos hr,
    ← Complex.exp_add, Real.log_pow]
  push_cast
  congr 1
  ring

/-- The diagonal with `−1` at the two adjacent positions acts by the product of their signs. -/
theorem complex_adjacentDiagonal_neg_character (d : Fin n → ComplexCharacterData)
    (s : Fin n → ℂ) (hij : i ≠ j) :
    characterInducingMultiplier (B := singletons n) (complexSingletonChar d) s
      (singletonLevi ℂ (adjacentDiagonal ℂ i j (-1) (-1))) =
        (-1 : ℂ) ^ (d i).weight * (-1 : ℂ) ^ (d j).weight := by
  have hweight (a : Fin n) : singletonWeight (complexSingletonChar d) s a (-1) =
      (-1 : ℂ) ^ (d a).weight := by
    have hn : ‖((-1 : ℂˣ) : ℂ)‖ = 1 := by simp
    rw [singletonWeight, normalizedAbsUnits_apply, hn, one_pow, Complex.ofReal_one,
      Complex.one_cpow, one_mul]
    change ((d a).character (Matrix.GeneralLinearGroup.det
      (GeneralLinear.scalar (-1) : Langlands.GeneralLinear 1 ℂ)) : ℂ) = _
    rw [det_scalar_one, (d a).character_eq, hn]
    simp
  rw [characterInducingMultiplier_adjacent _ hij, hweight, hweight]

/-- The diagonal with `−1` at the two adjacent positions acts by the sum of
the two real character parities. -/
theorem real_adjacentDiagonal_neg_character (d : Fin n → RealCharacterData)
    (s : Fin n → ℂ) (hij : i ≠ j) :
    characterInducingMultiplier (B := singletons n) (realSingletonChar d) s
      (singletonLevi ℝ (adjacentDiagonal ℝ i j (-1) (-1))) =
        (-1 : ℂ) ^ ((d i).parity + (d j).parity).val := by
  have hweight (a : Fin n) : singletonWeight (realSingletonChar d) s a (-1) =
      (-1 : ℂ) ^ (d a).parity.val := by
    have hn : ‖((-1 : ℝˣ) : ℝ)‖ = 1 := by simp
    rw [singletonWeight, normalizedAbsUnits_apply, hn, one_pow, Complex.ofReal_one,
      Complex.one_cpow, one_mul]
    change ((d a).character (Matrix.GeneralLinearGroup.det
      (GeneralLinear.scalar (-1) : Langlands.GeneralLinear 1 ℝ)) : ℂ) = _
    rw [det_scalar_one, (d a).character_eq]
    simp
  rw [characterInducingMultiplier_adjacent _ hij, hweight, hweight, ← pow_add, Fin.val_add]
  exact neg_one_pow_eq_pow_mod_two _

/-- The real signed chart becomes the sine-power weight times a compact evaluation. -/
theorem eval_adjacentSignedChart_real {π : Blocks ℝ (singletons n)} {s : Fin n → ℂ}
    (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hij : (j : ℕ) = (i : ℕ) + 1) (f : inducedKFinite π s)
    (g : Langlands.GeneralLinear n ℝ) {θ : ℝ} (hθ : 0 < Real.sin θ) :
    f.val (adjacentSignedChart ℝ i j (by omega) (cotan θ) * g) =
      (Real.sin θ : ℂ) ^ (s i - s j + (d i).exponent - (d j).exponent + 1) *
        f.val (blockRotation n i θ * g) := by
  rw [adjacentSignedChart_real_factor hij hθ.ne', eval_transvection_diagonal
    (realSingletonChar d) hχ (show i < j by omega)]
  let r := Units.mk0 (Real.sin θ)⁻¹ (inv_ne_zero hθ.ne')
  have hr : (r : ℝ) = (Real.sin θ)⁻¹ := rfl
  have hri : ((r⁻¹ : ℝˣ) : ℝ) = Real.sin θ := by simp [r]
  change (singletonWeight (realSingletonChar d) s i r⁻¹ *
    singletonWeight (realSingletonChar d) s j r) * _ = _
  rw [realSingletonWeight d s i r⁻¹ (by rwa [hri]),
    realSingletonWeight d s j r (by rw [hr]; exact inv_pos.mpr hθ), hri, hr,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hθ.le,
    ← div_eq_mul_inv, ← Complex.cpow_sub _ _ (by exact_mod_cast hθ.ne')]
  have hhalf := congrArg (fun x : ℝ => (x : ℂ)) (adj_halfExponent hij)
  push_cast at hhalf
  congr 2
  linear_combination hhalf

/-- The complex signed chart becomes the radial weight times a compact evaluation. -/
theorem eval_adjacentSignedChart_complex {π : Blocks ℂ (singletons n)} {s : Fin n → ℂ}
    (d : Fin n → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hij : (j : ℕ) = (i : ℕ) + 1) (hp : (i : ℕ) + 2 ≤ n) (f : inducedKFinite π s)
    (g : Langlands.GeneralLinear n ℂ) (z : ℂ) :
    f.val (adjacentSignedChart ℂ i j (by omega) z * g) =
      swapRadial (s i - s j + (d i).exponent - (d j).exponent) z *
        f.val (Unitary.toUnits (ComplexBlock.blockU i hp (chartCompact z)) * g) := by
  rw [adjacentSignedChart_complex_factor hij hp, eval_transvection_diagonal
    (complexSingletonChar d) hχ (show i < j by omega)]
  let r := complexChartRadiusUnit z
  have hr : (r : ℂ) = (chartRadius z : ℂ) := rfl
  have hri : ((r⁻¹ : ℂˣ) : ℂ) = ((chartRadius z)⁻¹ : ℝ) := by
    simp [hr, Complex.ofReal_inv]
  change (singletonWeight (complexSingletonChar d) s i r⁻¹ *
    singletonWeight (complexSingletonChar d) s j r) * _ = _
  rw [complexSingletonWeight_pos d s i r⁻¹ hri (inv_pos.mpr (chartRadius_pos z)),
    complexSingletonWeight_pos d s j r hr (chartRadius_pos z), ← Complex.exp_add, Real.log_inv,
    swapRadial, ← ComplexUnitary.chartRadius_sq, Real.log_pow]
  have hhalf := congrArg (fun x : ℝ => (x : ℂ)) (adj_halfExponent hij)
  push_cast at hhalf ⊢
  congr 2
  linear_combination -2 * (Real.log (chartRadius z) : ℂ) * hhalf

end Langlands.NormalizedIntertwining.Archimedean
