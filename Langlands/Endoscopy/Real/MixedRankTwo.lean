import Langlands.Endoscopy.Real.CompactTypePhase
import Langlands.Endoscopy.Real.MixedRankTwoFourier
import Langlands.Representation.Whittaker.UpperUnipotentCharacterFactorization
import Mathlib.Tactic.FinCases

/-! # The signed Jacquet chart and the compact phase for GL₂(ℂ) -/

noncomputable section
namespace Langlands.Endoscopy.Real.MixedRankTwo
open MeasureTheory Filter Topology Langlands.LocalFactor.Archimedean
open Langlands.Archimedean Langlands.GeneralLinear Langlands.Whittaker.UpperUnipotentCharacter
open Langlands.Shimura.KottwitzDual
open scoped ComplexConjugate Matrix

local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- The upper root in the pinning. -/
abbrev upper (z : ℂ) : G := (adjacentUnit (0 : Fin 1) z).val

lemma upper_val (z : ℂ) : (upper z).val = !![1, z; 0, 1] := by
  change Matrix.transvection (0 : Fin 2) 1 z = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transvection_apply]

lemma signedJ_val : (signedJ 2).val = !![0, 1; -1, 0] := by
  change signedAntidiagonal 2 ℂ = _
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [signedAntidiagonal, Fin.rev]

private def radius (z : ℂ) : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)

private theorem radius_pos (z : ℂ) : 0 < radius z := by unfold radius; positivity

private theorem radius_ne (z : ℂ) : (radius z : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (radius_pos z).ne'

private theorem radius_sq (z : ℂ) : (radius z : ℂ) ^ 2 = 1 + z * conj z := by
  rw [← Complex.ofReal_pow, radius, Real.sq_sqrt (by positivity), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_one]

/-- Unitary factor of `J n(z)` with positive torus part. -/
def compactPart (z : ℂ) : M :=
  !![-conj z / radius z, 1 / radius z; -1 / radius z, -z / radius z]

theorem compactPart_unitary (z : ℂ) : compactPart z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h := radius_ne z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compactPart, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring_nf <;> (try rw [radius_sq])
  all_goals ring

theorem compactPart_det (z : ℂ) : (compactPart z).det = 1 := by
  have h := radius_ne z
  simp [compactPart, Matrix.det_fin_two]
  field_simp
  rw [radius_sq]
  ring

private def compactUnit (z : ℂ) : G := Unitary.toUnits ⟨compactPart z, compactPart_unitary z⟩

private def torusPart (z : ℂ) : Fin 2 → ℂˣ :=
  ![(Units.mk0 (radius z : ℂ) (radius_ne z))⁻¹, Units.mk0 (radius z : ℂ) (radius_ne z)]

private lemma torusPart_val (z : ℂ) :
    (Iwasawa.diagonalUnits (torusPart z)).val = !![(radius z : ℂ)⁻¹, 0; 0, radius z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusPart]

private theorem factor_cell (z : ℂ) : signedJ 2 * upper z =
    Iwasawa.diagonalUnits (torusPart z) * upper (-conj z) * compactUnit z := by
  apply Units.ext
  have h := radius_ne z
  simp only [Units.val_mul, torusPart_val, signedJ_val, upper_val,
    show (compactUnit z).val = compactPart z from rfl, compactPart, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> (try rw [radius_sq]) <;> ring

lemma highest_two (m : Fin 2 → ℤ) (k : M) :
    compactHighestVector m k = k 0 0 ^ (m 0 - m 1) * k.det ^ m 1 := by
  simp [compactHighestVector, Fin.prod_univ_two, leadingMinor, highestExponent]

/-- The square includes the lower weight, which may be negative. -/
theorem phase_sq {m : Fin 2 → ℤ} {d : ℕ} (hd : m 0 - m 1 = d) :
    ((-Complex.I) ^ d) ^ 2 = centralValue m (-1) := by
  have he : m 0 = (d : ℤ) + m 1 := by omega
  rw [← pow_mul, Nat.mul_comm, pow_mul, neg_sq, Complex.I_sq]
  simp only [centralValue, Fin.prod_univ_two, angularCharacter, Units.val_neg, Units.val_one,
    norm_neg, norm_one, Complex.ofReal_one, div_one, he]
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, mul_assoc, ← mul_zpow]
  simp

private lemma cpow_half (x : ℝ) (hx : 0 ≤ x) :
    ((x ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = x := by
  simpa [Real.sqrt_sq hx] using
    (Complex.ofReal_cpow (sq_nonneg x) (1 / 2)).symm.trans
      (congrArg Complex.ofReal ((Real.sqrt_eq_rpow (x ^ 2)).symm.trans (Real.sqrt_sq hx)))

private theorem inducing_factor (m : Fin 2 → ℤ) (z : ℂ) :
    principalSeriesCharacter ℂ 2 (angularPositionCharacter m) (torusPart z) =
      ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
  have ht := radius_pos z
  have he : (1 + ‖z‖ ^ 2 : ℝ) = radius z ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [he]
  simp only [principalSeriesCharacter, Fin.prod_univ_two, angularPositionCharacter_fin,
    angularCharacter, torusPart, Matrix.cons_val_zero, Matrix.cons_val_one,
    Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, Complex.finrank_real_complex, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, sub_zero, Complex.ofReal_inv, div_self (radius_ne z),
    div_self (inv_ne_zero (radius_ne z)), one_zpow, one_mul]
  rw [show ((2 : ℂ) - 1) / 2 = 1 / 2 by ring,
    show (1 : ℂ) / 2 - 1 = -(1 / 2) by ring, Complex.cpow_neg,
    cpow_half _ (inv_pos.mpr ht).le, cpow_half _ ht.le, Complex.ofReal_inv, Complex.ofReal_pow,
    ← mul_inv, sq]

private theorem on_cell {m : Fin 2 → ℤ} {f : G → ℂ} (hf : f ∈ angularPrincipalSeries 2 m)
    (z : ℂ) : f (signedJ 2 * upper z) = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * f (compactUnit z) := by
  rw [factor_cell, hf.2 (torusPart z) (adjacentUnit (0 : Fin 1) (-conj z)), inducing_factor]

private theorem top_cell {m : Fin 2 → ℤ} {f : G → ℂ} {d : ℕ}
    (hf : IsMinimalTypeVector m f) (hd : m 0 - m 1 = d) (z : ℂ) :
    f (signedJ 2 * upper z) =
      ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * (-conj z / (radius z : ℂ)) ^ d := by
  rw [on_cell hf.1, hf.2 _ (show compactUnit z ∈ unitaryCompact ℂ 2 from compactPart_unitary z),
    highest_two, hd, zpow_natCast, show (compactUnit z).val = compactPart z from rfl,
    compactPart_det, one_zpow, mul_one]
  rfl

private theorem translate_cell {m : Fin 2 → ℤ} {f : G → ℂ} {d : ℕ}
    (hf : IsMinimalTypeVector m f) (hd : m 0 - m 1 = d) (z : ℂ) :
    rightTranslate (signedJ 2) f (signedJ 2 * upper z) =
      ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ * (-1 / (radius z : ℂ)) ^ d := by
  have hk : compactUnit z ∈ unitaryCompact ℂ 2 := compactPart_unitary z
  have hj : (signedJ 2).val.det = 1 := by rw [signedJ_val]; simp [Matrix.det_fin_two]
  rw [on_cell (m := m) (rightTranslate_mem hf.1 _), rightTranslate_apply,
    hf.2 _ (mul_mem hk (signedJ_mem_unitaryCompact _)), highest_two, hd, zpow_natCast,
    Units.val_mul, Matrix.det_mul, hj, show (compactUnit z).val = compactPart z from rfl,
    compactPart_det, one_mul, one_zpow, mul_one, signedJ_val]
  simp [compactPart, div_eq_mul_inv]

private theorem radial_powers (z s : ℂ) (d : ℕ) :
    ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-1 - (d / 2 + s)) =
    ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ / ((radius z : ℂ) ^ d) *
      ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s) := by
  have he : (1 + ‖z‖ ^ 2 : ℝ) = radius z ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hn : ((radius z ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (radius_pos z).ne')
  rw [he, Complex.cpow_sub _ _ hn, Complex.cpow_neg_one, Complex.cpow_add _ _ hn,
    div_eq_mul_one_div (d : ℂ) 2, Complex.cpow_nat_mul, cpow_half _ (radius_pos z).le,
    Complex.cpow_neg, div_mul_eq_div_div, div_eq_mul_inv _ (_ ^ s)]

/-- Jacquet integral on the unitary model deformed along the two opposite half-exponents. -/
def jacquet (f : G → ℂ) (s : ℂ) : ℂ :=
  ∫ z : ℂ, f (signedJ 2 * upper z) * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s) *
    complexStandardCharacter (-z) ∂complexStandardMeasure.measure

theorem jacquet_top {m : Fin 2 → ℤ} {f : G → ℂ} {d : ℕ}
    (hf : IsMinimalTypeVector m f) (hd : m 0 - m 1 = d) (s : ℂ) :
    jacquet f s = (-1) ^ d * fourier d d s := by
  rw [jacquet, fourier, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [top_cell hf hd, moment, radial_powers, div_pow, neg_eq_neg_one_mul (conj z), mul_pow]
  ring

theorem jacquet_translate {m : Fin 2 → ℤ} {f : G → ℂ} {d : ℕ}
    (hf : IsMinimalTypeVector m f) (hd : m 0 - m 1 = d) (s : ℂ) :
    jacquet (rightTranslate (signedJ 2) f) s = (-1) ^ d * fourier d 0 s := by
  rw [jacquet, fourier, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [translate_cell hf hd, moment, radial_powers, div_pow, pow_zero]
  ring

/-- The vector in the reversed induction with compact restriction `k ↦ f(J k)`. -/
def IsReversedVector (m : Fin 2 → ℤ) (g : G → ℂ) : Prop :=
  g ∈ angularPrincipalSeries 2 (m ∘ Fin.rev) ∧
    ∀ k ∈ unitaryCompact ℂ 2, g k = compactHighestVector m (signedJ 2 * k : G).val

/-- On the signed chart the reversed vector and the right translate agree. -/
theorem jacquet_reversed {m : Fin 2 → ℤ} {g : G → ℂ} {d : ℕ}
    (hg : IsReversedVector m g) (hd : m 0 - m 1 = d) (s : ℂ) :
    jacquet g s = (-1) ^ d * fourier d 0 s := by
  rw [jacquet, fourier, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hj : (signedJ 2).val.det = 1 := by rw [signedJ_val]; simp [Matrix.det_fin_two]
  have he : ((signedJ 2).val * compactPart z) 0 0 = -1 / (radius z : ℂ) := by
    rw [signedJ_val]
    simp [compactPart]
  rw [on_cell hg.1, hg.2 _ (show compactUnit z ∈ unitaryCompact ℂ 2 from compactPart_unitary z),
    highest_two, hd, zpow_natCast, Units.val_mul, Matrix.det_mul, hj,
    show (compactUnit z).val = compactPart z from rfl, compactPart_det, one_mul,
    one_zpow, mul_one, he, moment, radial_powers, div_pow, pow_zero]
  ring

/-- Restriction of a regularized Jacquet integral to the pair `f`, `R(J) f`. The
common nonzero factor allows a different normalization of the functional. -/
def HasJacquetValues (f : G → ℂ) (A B : ℂ) : Prop :=
  ∃ a : ℂ, a ≠ 0 ∧
    Tendsto (fun s : ℝ => a * jacquet f s) (𝓝[>] 0) (𝓝 A) ∧
    Tendsto (fun s : ℝ => a * jacquet (rightTranslate (signedJ 2) f) s) (𝓝[>] 0) (𝓝 B)

theorem restriction {m : Fin 2 → ℤ} {f : G → ℂ} {d : ℕ} {A B : ℂ}
    (h : FourierEvaluationStatement) (hf : IsMinimalTypeVector m f)
    (hd : m 0 - m 1 = d) (hp : 0 < d) (hv : HasJacquetValues f A B) :
    B ≠ 0 ∧ A = (-Complex.I) ^ d * B := by
  obtain ⟨a, ha, h₁, h₂⟩ := hv
  simp only [jacquet_top hf hd] at h₁
  simp only [jacquet_translate hf hd] at h₂
  exact phase_of_limits h hp ha h₁ h₂

/-- If a simple operator carries `f` to a known multiple `b` of the reversed vector,
the relation `ℓ_rev(M f) = C ℓ(f)` determines its local coefficient. -/
theorem forward_coefficient {m : Fin 2 → ℤ} {f g : G → ℂ} {d : ℕ} {A B b C : ℂ}
    (h : FourierEvaluationStatement) (hf : IsMinimalTypeVector m f) (hg : IsReversedVector m g)
    (hd : m 0 - m 1 = d) (hp : 0 < d)
    (h₁ : Tendsto (fun s : ℝ => jacquet f s) (𝓝[>] 0) (𝓝 A))
    (h₂ : Tendsto (fun s : ℝ => jacquet g s) (𝓝[>] 0) (𝓝 B))
    (he : b * B = C * A) : C = b * Complex.I ^ d := by
  have hv : HasJacquetValues f A B := by
    refine ⟨1, one_ne_zero, by simpa, ?_⟩
    simpa only [one_mul, jacquet_translate hf hd, jacquet_reversed hg hd] using h₂
  obtain ⟨hB, ha⟩ := restriction h hf hd hp hv
  have hA : A ≠ 0 := ha.symm ▸ mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) hB
  apply mul_right_cancel₀ hA
  rw [← he, ha, ← mul_assoc, mul_assoc b _ ((-Complex.I) ^ d), ← mul_pow]
  simp [← pow_two]

/-- On a highest vector, normalization and the eigenvector identity for `R(J⁻¹) T`
force the scalar. The last equality compares the square with the central character. -/
theorem phase {m : Fin 2 → ℤ} {f : G → ℂ} {d : ℕ} {c : ℂ}
    (h : FourierEvaluationStatement) (hf : IsMinimalTypeVector m f)
    (hd : m 0 - m 1 = d) (hp : 0 < d)
    (ℓ : (G → ℂ) →ₗ[ℂ] ℂ) (T : (G → ℂ) → (G → ℂ))
    (hv : HasJacquetValues f (ℓ f) (ℓ (rightTranslate (signedJ 2) f)))
    (hn : ℓ (T f) = ℓ f) (hc : rightTranslate (signedJ 2)⁻¹ (T f) = c • f) :
    c = (-Complex.I) ^ d ∧ c ^ 2 = centralValue m (-1) := by
  have ht : T f = c • rightTranslate (signedJ 2) f := by
    have he := congrArg (rightTranslate (signedJ 2)) hc
    rw [← rightTranslate_mul, mul_inv_cancel, map_smul] at he
    simpa using he
  obtain ⟨hne, he⟩ := restriction h hf hd hp hv
  rw [ht, map_smul, smul_eq_mul, he] at hn
  have heq := mul_right_cancel₀ hne hn
  exact ⟨heq, heq.symm ▸ phase_sq hd⟩

/-- The two-variable continuation when unipotent coordinates carry ordinary area. -/
def continuedMoment (d j : ℕ) (s : Fin 2 → ℂ) : ℂ :=
  2⁻¹ * ((-1) ^ d * transformed d j (s 0 - s 1))

theorem analytic_continuedMoment {d j : ℕ} (h : FourierEvaluationStatement) (hd : 0 < d)
    (hj : j ≤ d) : AnalyticOnNhd ℂ (continuedMoment d j) Set.univ := by
  intro x _
  have ha : AnalyticAt ℂ (fun s : Fin 2 → ℂ => s 0 - s 1) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt x).sub
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt x)
  exact analyticAt_const.mul (analyticAt_const.mul (((h.2 d j hd hj).1 _ (Set.mem_univ _)).comp ha))

private def root : UpperIndex 2 := ⟨(0, 1), by decide⟩

local instance : Unique (UpperIndex 2) where
  default := root
  uniq := by
    rintro ⟨⟨i,j⟩,h⟩
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)

private theorem unipotent_eq (x : UpperIndex 2 → ℂ) : unipotentOf x = upper (x root) := by
  apply Units.ext
  rw [unipotentOf_val, upper_val]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem character_eq (x : UpperIndex 2 → ℂ) :
    conj (unipotentCharacter psiC x) = (complexStandardCharacter (-(x root)) : ℂ) := by
  rw [unipotentCharacter, Whittaker.standardCharacter_apply, Fin.sum_univ_one]
  change conj (psiC.toAddChar (x root) : ℂ) = (psiC.toAddChar (-(x root)) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem gram_cell (z : ℂ) :
    (signedJ 2 * upper z).val * star (signedJ 2 * upper z).val =
      !![1, -conj z; -z, 1 + z * conj z] := by
  rw [Units.val_mul, signedJ_val, upper_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem modulus_cell (z : ℂ) :
    diagonalModulus 0 (signedJ 2 * upper z) = (1 + ‖z‖ ^ 2)⁻¹ ∧
    diagonalModulus 1 (signedJ 2 * upper z) = 1 + ‖z‖ ^ 2 := by
  have h₂ : trailingHeight 2 (signedJ 2 * upper z) = 1 := by
    rw [trailingHeight, gram_cell]
    simp [trailingMinor, Matrix.det_fin_two, Fin.rev]
  have h₁ : trailingHeight 1 (signedJ 2 * upper z) = 1 + ‖z‖ ^ 2 := by
    rw [trailingHeight, gram_cell]
    simp [trailingMinor, Fin.rev, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h₀ : trailingHeight 0 (signedJ 2 * upper z) = 1 := by
    simp [trailingHeight, trailingMinor, Matrix.det_fin_zero]
  simp [diagonalModulus, h₂, h₁, h₀, one_div]

theorem section_cell (f : G → ℂ) (s : Fin 2 → ℂ) (z : ℂ) :
    standardSection f s (signedJ 2 * upper z) =
      f (signedJ 2 * upper z) * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-(s 0 - s 1)) := by
  have hn : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [standardSection, Fin.prod_univ_two, (modulus_cell z).1, (modulus_cell z).2,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (by positivity), neg_sub,
    Complex.cpow_sub _ _ hn, div_eq_mul_inv, mul_comm _ (_ ^ s 1)]

/-- The two-variable Jacquet integral uses area, half the self-dual measure. -/
theorem jacquetIntegral_eq (f : G → ℂ) (s : Fin 2 → ℂ) :
    jacquetIntegral psiC f s = 2⁻¹ * jacquet f (s 0 - s 1) := by
  let F (z : ℂ) := f (signedJ 2 * upper z) * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-(s 0 - s 1)) *
    complexStandardCharacter (-z)
  have he : jacquetIntegral psiC f s = ∫ z : ℂ, F z := by
    refine Eq.trans ?_ ((volume_preserving_funUnique (UpperIndex 2) ℂ).integral_comp' F)
    apply integral_congr_ae
    filter_upwards with x
    rw [jacquetIntegrand, unipotent_eq, section_cell, character_eq]
    rfl
  rw [he]
  change _ = (2 : ℂ)⁻¹ * (∫ z : ℂ, F z ∂(2 : NNReal) • volume)
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  norm_num
  ring

/-- Pull back the entire Fourier formula along the difference of the two exponents. -/
theorem continuation {f : G → ℂ} {d j : ℕ}
    (h : FourierEvaluationStatement) (hp : 0 < d) (hj : j ≤ d)
    (he : ∀ s, jacquet f s = (-1) ^ d * fourier d j s) :
    IsJacquetContinuation psiC f (continuedMoment d j) := by
  refine ⟨analytic_continuedMoment h hp hj, ?_⟩
  intro s hs
  rw [jacquetIntegral_eq, he, ((h.2 d j hp hj).2 _ (hs 0 1 (by decide))).2]
  rfl

theorem functional_values {m : Fin 2 → ℤ} {f : G → ℂ} {d : ℕ}
    (h : FourierEvaluationStatement) (hf : IsMinimalTypeVector m f)
    (hd : m 0 - m 1 = d) (hp : 0 < d) :
    HasJacquetValues f (jacquetFunctional psiC f)
      (jacquetFunctional psiC (rightTranslate (signedJ 2) f)) := by
  rw [jacquetFunctional_eq (continuation h hp le_rfl (jacquet_top hf hd)),
    jacquetFunctional_eq (continuation h hp (Nat.zero_le d) (jacquet_translate hf hd))]
  refine ⟨2⁻¹, by norm_num, ?_, ?_⟩
  · simp only [jacquet_top hf hd, continuedMoment, Pi.zero_apply, sub_zero]
    exact ((fourier_limit h hp le_rfl).const_mul _).const_mul _
  · simp only [jacquet_translate hf hd, continuedMoment, Pi.zero_apply, sub_zero]
    exact ((fourier_limit h hp (Nat.zero_le d)).const_mul _).const_mul _

theorem ratio {m : Fin 2 → ℤ} {f : G → ℂ} {d : ℕ}
    (h : FourierEvaluationStatement) (hf : IsMinimalTypeVector m f)
    (hd : m 0 - m 1 = d) (hp : 0 < d) :
    jacquetFunctional psiC (rightTranslate (signedJ 2) f) ≠ 0 ∧
      jacquetRatio f = (-Complex.I) ^ d := by
  obtain ⟨hne, he⟩ := restriction h hf hd hp (functional_values h hf hd hp)
  exact ⟨hne, (div_eq_iff hne).mpr he⟩

/-- Compatibility with both the weight formula and the central square. -/
theorem ratio_spectralPhase {m : Fin 2 → ℤ} {f : G → ℂ} (h : FourierEvaluationStatement)
    (hf : IsMinimalTypeVector m f) (hm : m 1 < m 0) :
    jacquetRatio f = spectralPhase m ∧ jacquetRatio f ^ 2 = centralValue m (-1) := by
  have hd : m 0 - m 1 = ((m 0 - m 1).toNat : ℤ) := by omega
  have he : phaseExponent m = m 0 - m 1 := by
    rw [phaseExponent_eq, Fin.sum_univ_two]
    norm_num
    ring
  rw [(ratio h hf hd (by omega)).2, spectralPhase, he, hd, zpow_natCast]
  exact ⟨rfl, phase_sq hd⟩

/-- The forward local coefficient uses the reciprocal of the compact phase. -/
theorem jacquet_forward_coefficient {m : Fin 2 → ℤ} {f g : G → ℂ} {d : ℕ} {b C : ℂ}
    (h : FourierEvaluationStatement) (hf : IsMinimalTypeVector m f) (hg : IsReversedVector m g)
    (hd : m 0 - m 1 = d) (hp : 0 < d)
    (hc : b * jacquetFunctional psiC g = C * jacquetFunctional psiC f) :
    C = b * Complex.I ^ d := by
  have hg' : jacquetFunctional psiC g =
      jacquetFunctional psiC (rightTranslate (signedJ 2) f) := by
    rw [jacquetFunctional_eq (continuation h hp (Nat.zero_le d) (jacquet_reversed hg hd)),
      jacquetFunctional_eq (continuation h hp (Nat.zero_le d) (jacquet_translate hf hd))]
  rw [hg'] at hc
  obtain ⟨hne, he⟩ := restriction h hf hd hp (functional_values h hf hd hp)
  rw [he, ← mul_assoc] at hc
  rw [mul_right_cancel₀ hne hc, mul_assoc, ← mul_pow]
  simp [← pow_two]

/-- The rank-one spectral phase follows from the analytic moment evaluation and
multiplicity one. The nonvanishing in the scalar comparison is a conclusion. -/
theorem rankOnePhase (h : FourierEvaluationStatement)
    (hmult : MinimalTypeMultiplicityOneStatement) : RankOnePhaseStatement := by
  intro a b hab ℓ hℓ T f hf
  have hm : StrictAnti ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hab | exact False.elim (by revert hij; decide)
  let d := (a - b).toNat
  have hd : a - b = (d : ℤ) := (Int.toNat_of_nonneg (sub_nonneg.mpr hab.le)).symm
  have hp : 0 < d := by omega
  obtain ⟨hne, hr⟩ := ratio h hf hd hp
  obtain ⟨c, hc⟩ := exists_actsOnMinimalTypeBy hmult hm hf T
  rw [hd, zpow_natCast, ← hr, ← scalar_eq_jacquetRatio hℓ T hf hc hne]
  exact hc

end Langlands.Endoscopy.Real.MixedRankTwo
