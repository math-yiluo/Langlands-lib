import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningSphericalWeight
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-!
# Convergence of positive intertwining integrals over `ℝ` and `ℂ`

For a permutation `w` of `Fin (m + 1)` and a real exponent vector `e`, the positive intertwining
integral `y ↦ ∫ φ_e(w⁻¹ n y) dn` over `U ∩ w U⁻ w⁻¹` of the spherical weight `φ_e` is finite for
every `y` when `e_i - e_j > [F : ℝ] (j - i)` for every inversion `(i, j)` of `w`
(Gindikin–Karpelevich). See the paired Markdown.
-/

noncomputable section

open MeasureTheory Matrix Module
open scoped NNReal ENNReal ComplexConjugate

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean SphericalWeight

set_option backward.isDefEq.respectTransparency false

namespace PositiveIntertwining

variable {F : Type} [RCLike F] {m : ℕ}

/-! ### The integral and its composition law -/

section Integral

variable [MeasurableSpace F] [BorelSpace F]

/-- The positive intertwining integral `y ↦ ∫ Φ(w⁻¹ a y) da` over `U ∩ w U⁻ w⁻¹`, in the
inversion coordinates with the product of the additive measure `μ`. -/
def positiveIntegral (μ : Measure F) (w : Equiv.Perm (Fin (m + 1)))
    (Φ : Langlands.GeneralLinear (m + 1) F → ℝ≥0∞) (y : Langlands.GeneralLinear (m + 1) F) :
    ℝ≥0∞ :=
  ∫⁻ X, Φ ((permutation (m + 1) F w)⁻¹ * ((inversionCoordinates w).symm X).val * y)
    ∂Measure.pi fun _ : InversionRoot w => μ

omit [MeasurableSpace F] [BorelSpace F] in
theorem continuous_positiveIntegral_integrand {w : Equiv.Perm (Fin (m + 1))}
    {Φ : Langlands.GeneralLinear (m + 1) F → ℝ≥0∞} (hΦ : Continuous Φ)
    (y : Langlands.GeneralLinear (m + 1) F) :
    Continuous fun X : InversionRoot w → F =>
      Φ ((permutation (m + 1) F w)⁻¹ * ((inversionCoordinates w).symm X).val * y) :=
  hΦ.comp ((continuous_const.mul
    (continuous_subtype_val.comp (inversionCoordinates w).symm.continuous)).mul continuous_const)

theorem positiveIntegral_const_mul (μ : Measure F) (w : Equiv.Perm (Fin (m + 1))) (a : ℝ≥0∞)
    {Φ : Langlands.GeneralLinear (m + 1) F → ℝ≥0∞} (hΦ : Continuous Φ)
    (y : Langlands.GeneralLinear (m + 1) F) :
    positiveIntegral μ w (fun g => a * Φ g) y = a * positiveIntegral μ w Φ y :=
  lintegral_const_mul a (continuous_positiveIntegral_integrand hΦ y).measurable

/-- For a length-additive product the positive intertwining integrals compose. -/
theorem positiveIntegral_mul (μ : Measure F) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {w₁ w₂ : Equiv.Perm (Fin (m + 1))}
    (h : permutationInversionCount (m + 1) (w₁ * w₂) =
      permutationInversionCount (m + 1) w₁ + permutationInversionCount (m + 1) w₂)
    {Φ : Langlands.GeneralLinear (m + 1) F → ℝ≥0∞} (hΦ : Continuous Φ)
    (y : Langlands.GeneralLinear (m + 1) F) :
    positiveIntegral μ (w₁ * w₂) Φ y = positiveIntegral μ w₁ (positiveIntegral μ w₂ Φ) y := by
  have hp := inversionProduct_measurePreserving (F := F) h μ
  have hG := (continuous_positiveIntegral_integrand (w := w₁ * w₂) hΦ y).measurable
  rw [positiveIntegral, ← hp.lintegral_comp hG, lintegral_prod_symm]
  swap
  · exact (hG.comp hp.measurable).aemeasurable
  refine lintegral_congr fun X₁ => ?_
  rw [positiveIntegral]
  refine lintegral_congr fun X₂ => ?_
  congr 1
  simp only [Homeomorph.symm_apply_apply, inversionProduct_val, map_mul]
  group

omit [MeasurableSpace F] [BorelSpace F] in
theorem inversionCoordinates_symm_one (X : InversionRoot (1 : Equiv.Perm (Fin (m + 1))) → F) :
    ((inversionCoordinates (F := F) 1).symm X).val = 1 := by
  apply Units.ext
  ext i j
  rw [inversionCoordinates_symm_entry, dite_eq_right (fun h => lt_asymm h.1 h.2)]
  rfl

theorem positiveIntegral_one (μ : Measure F) [SigmaFinite μ]
    (Φ : Langlands.GeneralLinear (m + 1) F → ℝ≥0∞) (y : Langlands.GeneralLinear (m + 1) F) :
    positiveIntegral μ 1 Φ y = Φ y := by
  rw [positiveIntegral, Measure.pi_of_empty (x := isEmptyElim), lintegral_dirac,
    inversionCoordinates_symm_one, map_one, inv_one, one_mul, one_mul]

end Integral

/-! ### Simple reflections -/

section Simple

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

include hk in
/-- The coordinate matrix of a simple reflection's group is the elementary matrix. -/
theorem inversionCoordinates_symm_simpleReflection
    (X : InversionRoot (simpleReflection k k') → F) :
    ((inversionCoordinates (F := F) (simpleReflection k k')).symm X).val =
      PositiveSpherical.transvectionUnit k k' (PositiveSpherical.ne_of_succ hk)
        (X (PositiveSpherical.simpleRootUnique hk).default) := by
  apply Units.ext
  ext i j
  rw [inversionCoordinates_symm_entry, PositiveSpherical.transvectionUnit_val, transvection,
    Matrix.add_apply, single_apply]
  by_cases h : IsInversionRoot (simpleReflection k k') (i, j)
  · obtain ⟨rfl, rfl⟩ := (PositiveSpherical.isInversionRoot_simpleReflection_iff hk).mp h
    rw [dite_eq_left h, one_apply_ne (PositiveSpherical.ne_of_succ hk), zero_add,
      ite_eq_left (And.intro rfl rfl)]
    rfl
  · have hn : ¬(k = i ∧ k' = j) := fun h' =>
      h ((PositiveSpherical.isInversionRoot_simpleReflection_iff hk).mpr ⟨h'.1.symm, h'.2.symm⟩)
    rw [dite_eq_right h, ite_eq_right hn, add_zero, Matrix.one_apply]

include hk in
/-- For a simple reflection the integral is a single additive integral. -/
theorem positiveIntegral_simpleReflection [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    (Φ : Langlands.GeneralLinear (m + 1) F → ℝ≥0∞) (y : Langlands.GeneralLinear (m + 1) F) :
    positiveIntegral μ (simpleReflection k k') Φ y =
      ∫⁻ c, Φ ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        PositiveSpherical.transvectionUnit k k' (PositiveSpherical.ne_of_succ hk) c * y) ∂μ := by
  have hp : MeasurePreserving
      (@MeasurableEquiv.funUnique _ F (PositiveSpherical.simpleRootUnique hk) _)
      (Measure.pi fun _ : InversionRoot (simpleReflection k k') => μ) μ := by
    let _ := PositiveSpherical.simpleRootUnique hk
    convert measurePreserving_funUnique μ (InversionRoot (simpleReflection k k'))
  rw [positiveIntegral, ← hp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun X => ?_
  rw [inversionCoordinates_symm_simpleReflection hk]
  rfl

end Simple

/-! ### Scaling of an additive Haar measure of `F` -/

section Scaling

/-- Multiplication by `a` on `F`, as a real linear map, has determinant of absolute value
`‖a‖ ^ [F : ℝ]`. -/
theorem abs_det_mulLeft (a : F) :
    |LinearMap.det (LinearMap.mulLeft ℝ a)| = ‖a‖ ^ finrank ℝ F := by
  set D : F → ℝ := fun z => LinearMap.det (LinearMap.mulLeft ℝ z) with hD
  have hmul : ∀ z w : F, D (z * w) = D z * D w := fun z w => by
    simp only [hD, LinearMap.mulLeft_mul, LinearMap.det_comp]
  have hreal : ∀ r : ℝ, D (r : F) = r ^ finrank ℝ F := fun r => by
    have h : LinearMap.mulLeft ℝ (r : F) = r • LinearMap.id := by
      ext z
      simp [RCLike.real_smul_eq_coe_mul]
    simp only [hD, h, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hconj : ∀ z : F, D (conj z) = D z := fun z => by
    have h : LinearMap.mulLeft ℝ (conj z) =
        ((RCLike.conjAe (K := F)).toLinearEquiv : F →ₗ[ℝ] F) ∘ₗ LinearMap.mulLeft ℝ z ∘ₗ
          ((RCLike.conjAe (K := F)).toLinearEquiv.symm : F →ₗ[ℝ] F) := by
      ext w
      simp only [LinearMap.mulLeft_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, AlgEquiv.toLinearEquiv_apply,
        map_mul]
      exact congrArg _ (RCLike.conjAe.apply_symm_apply w).symm
    simp only [hD, h, LinearMap.det_conj]
  have hsq : D a ^ 2 = (‖a‖ ^ finrank ℝ F) ^ 2 := by
    calc D a ^ 2 = D a * D (conj a) := by rw [hconj, sq]
      _ = D ((‖a‖ ^ 2 : ℝ) : F) := by rw [← hmul, RCLike.mul_conj, RCLike.ofReal_pow]
      _ = _ := by rw [hreal, ← pow_mul, ← pow_mul, mul_comm]
  rw [← abs_of_nonneg (pow_nonneg (norm_nonneg a) _)]
  exact sq_eq_sq_iff_abs_eq_abs _ _ |>.mp hsq

variable [MeasurableSpace F] [BorelSpace F]

/-- `∫ f(t + a c) dμ(c) = ‖a‖^{-[F : ℝ]} ∫ f dμ` for an additive Haar measure `μ`. -/
theorem lintegral_comp_add_mul (μ : Measure F) [μ.IsAddHaarMeasure] (f : F → ℝ≥0∞) (t : F)
    {a : F} (ha : a ≠ 0) :
    ∫⁻ c, f (t + a * c) ∂μ = ENNReal.ofReal (‖a‖ ^ finrank ℝ F)⁻¹ * ∫⁻ c, f c ∂μ := by
  have hdet : LinearMap.det (LinearMap.mulLeft ℝ a) ≠ 0 := by
    rw [← abs_ne_zero, abs_det_mulLeft]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
  let g : F ≃ᵐ F := (Homeomorph.mulLeft₀ a ha).toMeasurableEquiv
  have hmap : Measure.map g μ =
      ENNReal.ofReal |(LinearMap.det (LinearMap.mulLeft ℝ a))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  calc ∫⁻ c, f (t + a * c) ∂μ = ∫⁻ c, f (t + c) ∂(Measure.map g μ) :=
        (lintegral_map_equiv (fun c => f (t + c)) g).symm
    _ = _ := by
        rw [hmap, lintegral_smul_measure, lintegral_add_left_eq_self, abs_inv, abs_det_mulLeft, smul_eq_mul]

end Scaling

/-! ### The rank one Iwasawa decomposition -/

section RankOne

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

/-- `r(c) = √(1 + ‖c‖²)`. -/
def rankOneRadius (c : F) : ℝ := √(1 + ‖c‖ ^ 2)

theorem rankOneRadius_pos (c : F) : 0 < rankOneRadius c :=
  Real.sqrt_pos.mpr (by positivity)

theorem rankOneRadius_mul_self (c : F) :
    (rankOneRadius c : F) * (rankOneRadius c : F) = 1 + c * conj c := by
  rw [← RCLike.ofReal_mul, rankOneRadius, Real.mul_self_sqrt (by positivity), RCLike.mul_conj]
  push_cast
  ring

variable (k k') in
/-- The diagonal of the upper triangular factor: `r⁻¹` at `k`, `r` at `k'` and `1` elsewhere. -/
def rankOneDiagonal (c : F) (p : Fin (m + 1)) : F :=
  if p = k then (rankOneRadius c : F)⁻¹ else if p = k' then (rankOneRadius c : F) else 1

variable (k k') in
/-- The upper triangular factor `diag(r⁻¹, r) (1 + c̄ E_{k k'})` of `s⁻¹ (1 + c E_{k k'})`. -/
def rankOneUpper (c : F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  diagonal (rankOneDiagonal k k' c) + single k k' (conj c * (rankOneRadius c : F)⁻¹)

variable (k k') in
/-- The unitary factor of `s⁻¹ (1 + c E_{k k'})`: the block `[[-c̄, 1], [1, c]] / r` on the rows
and columns `k, k'` and the identity elsewhere. -/
def rankOneUnitary (c : F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun i j =>
    if i = k then
      (if j = k then -conj c * (rankOneRadius c : F)⁻¹
        else if j = k' then (rankOneRadius c : F)⁻¹ else 0)
    else if i = k' then
      (if j = k then (rankOneRadius c : F)⁻¹ else if j = k' then c * (rankOneRadius c : F)⁻¹
        else 0)
    else if i = j then 1 else 0

include hk in
theorem rankOneUpper_isUpperTriangular (c : F) :
    (rankOneUpper k k' c).IsUpperTriangular := by
  intro i j hji
  have hji' : j < i := hji
  rw [rankOneUpper, Matrix.add_apply, diagonal_apply_ne _ hji'.ne', single_apply_of_ne, add_zero]
  rintro ⟨rfl, rfl⟩
  exact lt_asymm (PositiveSpherical.lt_of_succ hk) hji'

include hk in
theorem rankOneUpper_apply_diag (c : F) (p : Fin (m + 1)) :
    rankOneUpper k k' c p p = rankOneDiagonal k k' c p := by
  rw [rankOneUpper, Matrix.add_apply, diagonal_apply_eq, single_apply_of_ne, add_zero]
  rintro ⟨rfl, h⟩
  exact PositiveSpherical.ne_of_succ hk h.symm

include hk in
theorem rankOneUnitary_mul_star (c : F) :
    rankOneUnitary k k' c * star (rankOneUnitary k k' c) = 1 := by
  have hkk := PositiveSpherical.ne_of_succ hk
  have hr : (rankOneRadius c : F) ≠ 0 := RCLike.ofReal_ne_zero.mpr (rankOneRadius_pos c).ne'
  have hrr := rankOneRadius_mul_self c
  have hrc : conj (rankOneRadius c : F) = rankOneRadius c := RCLike.conj_ofReal _
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i = k ∨ i = k'
  · rw [Fintype.sum_eq_add k k' hkk fun l hl => by
      rcases hi with rfl | rfl <;> simp [rankOneUnitary, hl.1, hl.2, hkk.symm]]
    rcases hi with rfl | rfl
    · by_cases hj : j = i
      · subst hj
        simp only [rankOneUnitary, Matrix.of_apply, star_apply, RCLike.star_def, ite_true,
          hkk.symm, ite_false, map_mul, map_neg, map_inv₀, hrc, RCLike.conj_conj, one_apply_eq]
        field_simp
        linear_combination (-1 : F) * hrr
      · by_cases hj' : j = k'
        · subst hj'
          simp only [rankOneUnitary, Matrix.of_apply, star_apply, RCLike.star_def, ite_true,
            hkk.symm, hkk, ite_false, map_mul, map_inv₀, hrc,
            one_apply_ne hkk]
          ring
        · simp [rankOneUnitary, hj, hj', one_apply_ne (Ne.symm hj)]
    · by_cases hj : j = k
      · subst hj
        simp only [rankOneUnitary, Matrix.of_apply, star_apply, RCLike.star_def, ite_true,
          hkk.symm, hkk, ite_false, map_mul, map_neg, map_inv₀, hrc, RCLike.conj_conj,
          one_apply_ne hkk.symm]
        ring
      · by_cases hj' : j = i
        · subst hj'
          simp only [rankOneUnitary, Matrix.of_apply, star_apply, RCLike.star_def, ite_true,
            hkk.symm, hkk, ite_false, map_mul, map_inv₀, hrc,
            one_apply_eq]
          field_simp
          linear_combination (-1 : F) * hrr
        · simp [rankOneUnitary, hj, hj', one_apply_ne (Ne.symm hj')]
  · push Not at hi
    rw [Fintype.sum_eq_single i fun l hl => by simp [rankOneUnitary, hi.1, hi.2, Ne.symm hl]]
    by_cases hj : j = k ∨ j = k'
    · rcases hj with rfl | rfl <;>
        simp [rankOneUnitary, hi.1, hi.2, one_apply_ne hi.1, one_apply_ne hi.2]
    · push Not at hj
      by_cases hij : i = j
      · subst hij
        simp [rankOneUnitary, hi.1, hi.2]
      · simp [rankOneUnitary, hi.1, hi.2, hj.1, hj.2, Ne.symm hij, one_apply_ne hij]

include hk in
/-- `s⁻¹ (1 + c E_{k k'})` is the product of the upper triangular and unitary factors. -/
theorem permutation_inv_mul_transvectionUnit_val (c : F) :
    ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        PositiveSpherical.transvectionUnit k k' (PositiveSpherical.ne_of_succ hk) c).val =
      rankOneUpper k k' c * rankOneUnitary k k' c := by
  have hkk := PositiveSpherical.ne_of_succ hk
  have hr : (rankOneRadius c : F) ≠ 0 := RCLike.ofReal_ne_zero.mpr (rankOneRadius_pos c).ne'
  have hrr := rankOneRadius_mul_self c
  have hsk : simpleReflection k k' k = k' := by rw [simpleReflection, Equiv.swap_apply_left]
  have hsk' : simpleReflection k k' k' = k := by rw [simpleReflection, Equiv.swap_apply_right]
  ext i j
  change ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
    PositiveSpherical.transvectionUnit k k' hkk c) i j = _
  rw [permutation_inv, permutation_mul_entry, inv_inv, rankOneUpper, Matrix.add_mul,
    Matrix.add_apply, diagonal_mul, PositiveSpherical.transvectionUnit_val, transvection,
    Matrix.add_apply]
  by_cases hi : i = k
  · subst hi
    rw [single_mul_apply_same, hsk]
    by_cases hj : j = i
    · subst hj
      simp only [rankOneDiagonal, rankOneUnitary, Matrix.of_apply, ite_true, hkk.symm, hkk,
        ite_false, single_apply, one_apply_ne hkk.symm, and_false, add_zero]
      field_simp
      ring
    · by_cases hj' : j = k'
      · subst hj'
        simp only [rankOneDiagonal, rankOneUnitary, Matrix.of_apply, ite_true, hkk.symm,
          hkk, ite_false, single_apply, one_apply_eq, and_true,
          add_zero]
        field_simp
        linear_combination hrr
      · simp [rankOneDiagonal, rankOneUnitary, hj, hj', hkk, hkk.symm,
          one_apply_ne (Ne.symm hj')]
  · rw [single_mul_apply_of_ne (h := hi), add_zero]
    by_cases hi' : i = k'
    · subst hi'
      rw [hsk']
      by_cases hj : j = k
      · subst hj
        simp only [rankOneDiagonal, rankOneUnitary, Matrix.of_apply, ite_true, hi, ite_false,
          single_apply, one_apply_eq, and_false, add_zero]
        field_simp
      · by_cases hj' : j = i
        · subst hj'
          simp only [rankOneDiagonal, rankOneUnitary, Matrix.of_apply, ite_true, hi,
            ite_false, single_apply, one_apply_ne hkk, zero_add, and_self]
          field_simp
        · simp [rankOneDiagonal, rankOneUnitary, hi, hj, hj', Ne.symm hj',
            one_apply_ne (Ne.symm hj)]
    · have hsi : simpleReflection k k' i = i := by
        rw [simpleReflection, Equiv.swap_apply_of_ne_of_ne hi hi']
      rw [hsi]
      simp only [rankOneDiagonal, rankOneUnitary, Matrix.of_apply, hi, hi', ite_false, one_mul,
        single_apply]
      by_cases hij : i = j
      · subst hij
        simp [Ne.symm hi]
      · simp [hij, Ne.symm hi, one_apply_ne hij]

end RankOne

/-! ### Exponents and the root condition -/

section Exponents

variable (F) in
/-- The exponent `(w • e)_t = e_{w t} + [F : ℝ] (w t - t)` of the spherical weight produced by the
positive intertwining integral of `w`. -/
def weylExponent (w : Equiv.Perm (Fin (m + 1))) (e : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun t => e (w t) + (finrank ℝ F : ℝ) * (((w t : ℕ) : ℝ) - (t : ℕ))

variable (F) in
/-- The convergence condition for `w`: `e_i - e_j > [F : ℝ] (j - i)` for every root `(i, j)`
with `i < j` and `w j < w i`. -/
def RootCondition (w : Equiv.Perm (Fin (m + 1))) (e : Fin (m + 1) → ℝ) : Prop :=
  ∀ i j : Fin (m + 1), i < j → w j < w i →
    (finrank ℝ F : ℝ) * (((j : ℕ) : ℝ) - (i : ℕ)) < e i - e j

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

include hk in
/-- The root condition passes from `w` to `w s` and the exponent `s • e` along a descent
`w k' < w k` of the simple reflection `s` at `k`. -/
theorem rootCondition_weylExponent_simpleReflection {w : Equiv.Perm (Fin (m + 1))}
    (hdesc : w k' < w k) {e : Fin (m + 1) → ℝ} (he : RootCondition F w e) :
    RootCondition F (w * simpleReflection k k') (weylExponent F (simpleReflection k k') e) := by
  intro i j hij hwij
  have hne : ¬(i = k ∧ j = k') := by
    rintro ⟨rfl, rfl⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, simpleReflection, Equiv.swap_apply_right,
      Equiv.swap_apply_left] at hwij
    exact lt_asymm hdesc hwij
  have h := he _ _ (PositiveSpherical.lt_of_simpleReflection_lt hk hij hne) hwij
  simp only [weylExponent]
  linarith

include hk in
/-- The exponent identity behind the simple reflection formula. -/
theorem prod_norm_rpow_weylExponent_simpleReflection (e : Fin (m + 1) → ℝ) (a : Fin (m + 1) → Fˣ) :
    (∏ p, ‖(a (simpleReflection k k' p) : F)‖ ^ e p) *
        (‖((a k : F))⁻¹ * (a k' : F)‖ ^ finrank ℝ F)⁻¹ =
      ∏ p, ‖(a p : F)‖ ^ weylExponent F (simpleReflection k k') e p := by
  have hkk := PositiveSpherical.ne_of_succ hk
  have hpos : ∀ p, 0 < ‖(a p : F)‖ := fun p => norm_pos_iff.mpr (a p).ne_zero
  simp only [weylExponent, Real.rpow_add (hpos _), Finset.prod_mul_distrib]
  congr 1
  · refine (Equiv.prod_comp (simpleReflection k k') _).symm.trans (Finset.prod_congr rfl fun p _ => ?_)
    rw [simpleReflection, Equiv.swap_apply_self]
  · have hk' : ((k' : ℕ) : ℝ) = (k : ℕ) + 1 := by exact_mod_cast hk.symm
    rw [Fintype.prod_eq_mul k k' hkk fun p hp => by
      rw [simpleReflection, Equiv.swap_apply_of_ne_of_ne hp.1 hp.2, sub_self, mul_zero,
        Real.rpow_zero]]
    rw [simpleReflection, Equiv.swap_apply_left, Equiv.swap_apply_right, hk', norm_mul,
      norm_inv, mul_pow, inv_pow, mul_inv, inv_inv]
    congr 1
    · rw [show (finrank ℝ F : ℝ) * ((k : ℕ) + 1 - (k : ℕ)) = (finrank ℝ F : ℕ) by ring,
        Real.rpow_natCast]
    · rw [show (finrank ℝ F : ℝ) * ((k : ℕ) - ((k : ℕ) + 1)) = -((finrank ℝ F : ℕ) : ℝ) by ring,
        Real.rpow_neg (hpos _).le, Real.rpow_natCast]

end Exponents

/-! ### The intertwining integral of a simple reflection on a spherical weight -/

section SimpleSpherical

variable {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

include hk in
/-- `φ_e(s⁻¹ (1 + c E_{k k'})) = (1 + ‖c‖²) ^ ((e_{k'} - e_k) / 2)`. -/
theorem sphericalWeight_permutation_inv_mul_transvectionUnit (e : Fin (m + 1) → ℝ) (c : F) :
    sphericalWeight e ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        PositiveSpherical.transvectionUnit k k' (PositiveSpherical.ne_of_succ hk) c) =
      (1 + ‖c‖ ^ 2) ^ ((e k' - e k) / 2) := by
  have hkk := PositiveSpherical.ne_of_succ hk
  have hr := rankOneRadius_pos c
  rw [sphericalWeight_eq e (permutation_inv_mul_transvectionUnit_val hk c)
    (rankOneUpper_isUpperTriangular hk c) (rankOneUnitary_mul_star hk c)]
  rw [Finset.prod_congr rfl fun p _ => by rw [rankOneUpper_apply_diag hk],
    Fintype.prod_eq_mul k k' hkk fun p hp => by
      simp [rankOneDiagonal, hp.1, hp.2]]
  simp only [rankOneDiagonal, ite_true, hkk.symm, ite_false, norm_inv, RCLike.norm_ofReal,
    abs_of_pos hr]
  rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, rankOneRadius,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- Conjugating `1 + c E_{k k'}` by a diagonal matrix rescales `c`. -/
theorem transvectionUnit_mul_diagonalUnits (hkk : k ≠ k') (a : Fin (m + 1) → Fˣ) (c : F) :
    PositiveSpherical.transvectionUnit k k' hkk c * Iwasawa.diagonalUnits a =
      Iwasawa.diagonalUnits a *
        PositiveSpherical.transvectionUnit k k' hkk ((a k : F)⁻¹ * (a k' : F) * c) := by
  apply Units.ext
  ext i j
  simp only [Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.mul_diagonal, Matrix.diagonal_mul,
    PositiveSpherical.transvectionUnit_val, transvection, Matrix.add_apply, single_apply]
  by_cases h : k = i ∧ k' = j
  · obtain ⟨rfl, rfl⟩ := h
    simp only [one_apply_ne hkk, and_self, ite_true, zero_add]
    field_simp [(a k).ne_zero]
  · simp only [h, ite_false, add_zero]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [one_apply_ne hij]

/-- Conjugating a diagonal matrix by a permutation permutes its entries. -/
theorem permutation_inv_mul_diagonalUnits_mul (w : Equiv.Perm (Fin (m + 1)))
    (a : Fin (m + 1) → Fˣ) :
    (permutation (m + 1) F w)⁻¹ * Iwasawa.diagonalUnits a * permutation (m + 1) F w =
      Iwasawa.diagonalUnits (fun i => a (w i)) := by
  apply Units.ext
  ext i j
  rw [permutation_inv_conj_entry]
  change diagonal (fun i => (a i : F)) (w i) (w j) = diagonal (fun i => (a (w i) : F)) i j
  simp only [diagonal_apply, w.injective.eq_iff]

include hk in
/-- The spherical weight of `s⁻¹ (1 + c E_{k k'}) y` at an Iwasawa decomposition
`y = diag(a) u κ`. -/
theorem sphericalWeight_simpleReflection_iwasawa (e : Fin (m + 1) → ℝ) (a : Fin (m + 1) → Fˣ)
    (u : upperUnipotent (m + 1) F) {κ : Langlands.GeneralLinear (m + 1) F}
    (hκ : κ ∈ unitaryCompact F (m + 1)) (c : F) :
    sphericalWeight e ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        PositiveSpherical.transvectionUnit k k' (PositiveSpherical.ne_of_succ hk) c *
          (Iwasawa.diagonalUnits a * u.val * κ)) =
      (∏ p, ‖(a (simpleReflection k k' p) : F)‖ ^ e p) *
        sphericalWeight e ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
          PositiveSpherical.transvectionUnit k k' (PositiveSpherical.ne_of_succ hk)
            (u.val k k' + (a k : F)⁻¹ * (a k' : F) * c)) := by
  have hkk := PositiveSpherical.ne_of_succ hk
  set P := permutation (m + 1) F (simpleReflection k k') with hP
  set c' := (a k : F)⁻¹ * (a k' : F) * c with hc'
  set t := u.val k k' + c' with ht
  set v := PositiveSpherical.transvectionUnit k k' hkk c' * u.val *
    (PositiveSpherical.transvectionUnit k k' hkk t)⁻¹ with hv
  have hvu : v ∈ upperUnipotent (m + 1) F :=
    mul_mem (mul_mem (PositiveSpherical.transvectionUnit_mem_upperUnipotent
      (PositiveSpherical.lt_of_succ hk) c') u.2)
      (inv_mem (PositiveSpherical.transvectionUnit_mem_upperUnipotent
        (PositiveSpherical.lt_of_succ hk) t))
  have hv0 : v k k' = 0 := PositiveSpherical.transvection_conj_entry hk u.2 c'
  have hv' := PositiveSpherical.permutation_inv_conj_mem_upperUnipotent_of_entry hk hvu hv0
  have hD := permutation_inv_mul_diagonalUnits_mul (F := F) (simpleReflection k k') a
  have hx := transvectionUnit_mul_diagonalUnits hkk a c
  rw [← hP] at hD hv'
  have key : P⁻¹ * PositiveSpherical.transvectionUnit k k' hkk c *
      (Iwasawa.diagonalUnits a * u.val * κ) =
      (Iwasawa.diagonalUnits (fun i => a (simpleReflection k k' i)) * (P⁻¹ * v * P)) *
        (P⁻¹ * PositiveSpherical.transvectionUnit k k' hkk t) * κ := by
    rw [← hD]
    simp only [hv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
    rw [← mul_assoc (PositiveSpherical.transvectionUnit k k' hkk c), hx, mul_assoc]
  have hT : (Iwasawa.diagonalUnits (fun i => a (simpleReflection k k' i)) *
      (P⁻¹ * v * P)).val.IsUpperTriangular :=
    (Matrix.blockTriangular_diagonal _).mul hv'.1
  rw [key, sphericalWeight_mul_unitary e _ hκ, sphericalWeight_upperTriangular_mul e hT]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.diagonal_mul]
  change ‖(a (simpleReflection k k' p) : F) * (P⁻¹ * v * P) p p‖ ^ e p = _
  rw [hv'.2 p, mul_one]

variable [MeasurableSpace F] [BorelSpace F]

include hk in
/-- The positive intertwining integral of a simple reflection maps the spherical weight of `e`
to a multiple of the spherical weight of `s • e`. -/
theorem positiveIntegral_simpleReflection_spherical (μ : Measure F) [μ.IsAddHaarMeasure]
    (e : Fin (m + 1) → ℝ) (y : Langlands.GeneralLinear (m + 1) F) :
    positiveIntegral μ (simpleReflection k k') (fun g => ENNReal.ofReal (sphericalWeight e g)) y =
      (∫⁻ c, ENNReal.ofReal ((1 + ‖c‖ ^ 2) ^ ((e k' - e k) / 2)) ∂μ) *
        ENNReal.ofReal (sphericalWeight (weylExponent F (simpleReflection k k') e) y) := by
  obtain ⟨a, u, κ, hκ, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact y
  have hA : 0 ≤ ∏ p, ‖(a (simpleReflection k k' p) : F)‖ ^ e p :=
    Finset.prod_nonneg fun p _ => Real.rpow_nonneg (norm_nonneg _) _
  have hlam : (a k : F)⁻¹ * (a k' : F) ≠ 0 := mul_ne_zero (inv_ne_zero (a k).ne_zero) (a k').ne_zero
  rw [positiveIntegral_simpleReflection hk]
  simp_rw [sphericalWeight_simpleReflection_iwasawa hk e a u hκ, ENNReal.ofReal_mul hA]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_add_mul μ (fun c => ENNReal.ofReal (sphericalWeight e
      ((permutation (m + 1) F (simpleReflection k k'))⁻¹ *
        PositiveSpherical.transvectionUnit k k' (PositiveSpherical.ne_of_succ hk) c))) _ hlam]
  simp_rw [sphericalWeight_permutation_inv_mul_transvectionUnit hk e]
  rw [sphericalWeight_iwasawa _ a u hκ, ← prod_norm_rpow_weylExponent_simpleReflection hk e a,
    ENNReal.ofReal_mul hA, ← mul_assoc, mul_comm]

/-- The rank one integral is finite when `e_k - e_{k'} > [F : ℝ]`. -/
theorem lintegral_rankOne_lt_top (μ : Measure F) [μ.IsAddHaarMeasure] {e : Fin (m + 1) → ℝ}
    (he : (finrank ℝ F : ℝ) < e k - e k') :
    ∫⁻ c, ENNReal.ofReal ((1 + ‖c‖ ^ 2) ^ ((e k' - e k) / 2)) ∂μ < ⊤ := by
  have h := (integrable_rpow_neg_one_add_norm_sq (μ := μ) he).lintegral_lt_top
  convert h using 4
  ring_nf

end SimpleSpherical

/-! ### Convergence -/

section Convergence

variable [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace F] [BorelSpace F] in
/-- The spherical weight, viewed in `ℝ≥0∞`, is continuous. -/
theorem continuous_ofReal_sphericalWeight (e : Fin (m + 1) → ℝ) :
    Continuous fun g : Langlands.GeneralLinear (m + 1) F => ENNReal.ofReal (sphericalWeight e g) :=
  ENNReal.continuous_ofReal.comp (continuous_sphericalWeight e)

/-- **Gindikin–Karpelevich convergence.** Under the root condition for `w`, the positive
intertwining integral of `w` on the spherical weight of `e` is finite at every `y`. -/
theorem positiveIntegral_spherical_lt_top (μ : Measure F) [μ.IsAddHaarMeasure]
    (w : Equiv.Perm (Fin (m + 1))) {e : Fin (m + 1) → ℝ} (he : RootCondition F w e)
    (y : Langlands.GeneralLinear (m + 1) F) :
    positiveIntegral μ w (fun g => ENNReal.ofReal (sphericalWeight e g)) y < ⊤ := by
  suffices h : ∀ n, ∀ w : Equiv.Perm (Fin (m + 1)), permutationInversionCount (m + 1) w = n →
      ∀ e, RootCondition F w e → ∀ y,
        positiveIntegral μ w (fun g => ENNReal.ofReal (sphericalWeight e g)) y < ⊤ from
    h _ w rfl e he y
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn e he y
    by_cases hw : w = 1
    · subst hw
      rw [positiveIntegral_one]
      exact ENNReal.ofReal_lt_top
    · obtain ⟨k, k', hk, hdesc⟩ := PositiveSpherical.exists_descent hw
      have hlt : permutationInversionCount (m + 1) (w * simpleReflection k k') < n := by
        have := permutationInversionCount_mul_simpleReflection hk hdesc
        omega
      have hw' : w * simpleReflection k k' * simpleReflection k k' = w := by
        rw [mul_assoc, PositiveSpherical.simpleReflection_mul_self, mul_one]
      have hs : positiveIntegral μ (simpleReflection k k')
          (fun g => ENNReal.ofReal (sphericalWeight e g)) =
          fun g => (∫⁻ c, ENNReal.ofReal ((1 + ‖c‖ ^ 2) ^ ((e k' - e k) / 2)) ∂μ) *
            ENNReal.ofReal (sphericalWeight (weylExponent F (simpleReflection k k') e) g) :=
        funext fun g => positiveIntegral_simpleReflection_spherical hk μ e g
      have hroot : (finrank ℝ F : ℝ) < e k - e k' := by
        have h := he k k' (PositiveSpherical.lt_of_succ hk) hdesc
        have hk' : ((k' : ℕ) : ℝ) = (k : ℕ) + 1 := by exact_mod_cast hk.symm
        rw [hk', add_sub_cancel_left, mul_one] at h
        exact h
      rw [← hw', positiveIntegral_mul μ (PositiveSpherical.permutationInversionCount_descent hk hdesc)
        (continuous_ofReal_sphericalWeight e), hs,
        positiveIntegral_const_mul μ _ _ (continuous_ofReal_sphericalWeight _)]
      exact ENNReal.mul_lt_top (lintegral_rankOne_lt_top μ hroot)
        (ih _ hlt _ rfl _ (rootCondition_weylExponent_simpleReflection hk hdesc he) y)

end Convergence

end PositiveIntertwining

end Langlands.NormalizedIntertwining.Archimedean
