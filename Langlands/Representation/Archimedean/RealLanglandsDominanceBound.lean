import Langlands.Representation.Archimedean.RealLanglandsDominanceAsymptotics

/-!
# An upper bound for matrix coefficients of a real standard module along a central scaling

Let `ds` be a list of real blocks of rank `N = ∑ sz i` whose block exponents
`t = realPositionBlockExponent ds` are nonincreasing in the position, `u` an `O(N)`-finite
function of the dual principal series and `w` an `O(N)`-finite function of the standard module
of `ds`. For every `δ > 0`, `|∫_{O(N)} u(κ d_{n+1}) w(κ) dκ|` is at most a constant times
`(n + 1)^{scaleExponent sz (t - δ ·)}` for large `n` (`exists_upper_ds`). The exponents `t` are
not required to separate the classes of `sz`; the perturbation `t - δ l` does.

The proof bounds the matrix coefficient by the integral of the comparison function
`expFun N (-t)` (`exists_norm_integral_le`, from `realInducedStandardBound`), compares
`expFun N (-t)` with `expFun N (-(t - δ ·))` on `O(N) d_s` (`norm_expFun_le_add`, a Gram
determinant estimate), and applies the asymptotics of `RealLanglandsDominanceAsymptotics` to an
auxiliary principal series of characters with the strictly decreasing exponents `t - δ l`
(`exists_upper_expFun`).
-/

noncomputable section

open MeasureTheory Matrix Filter Topology

open scoped Matrix.Norms.Operator

namespace Langlands.Archimedean

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace RealLanglandsDominance

open RealInducedBlockBound RealInducedTorusCore RealLeviChart GramFormula RealLeviTorus
  RealLeviLimit RealParabolicLimitValue RealInducedStandardBound PrincipalSeriesExtension
open RealPrincipalSeriesDuality PartialJacquet RealStrictCharacterLanglandsQuotient

attribute [local instance] measurableSpaceK

local instance borelSpaceK_db (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

attribute [local instance] RealBlockLimit.secondCountableTopology_unitaryCompact

/-! ## Integrals over `O(N)` and the torus -/

section Torus

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem integrable_haarK {F : unitaryCompact ℝ N → E} (hF : Continuous F) :
    Integrable F (haarK N) := by
  obtain ⟨M, hM⟩ := (isCompact_range hF).isBounded.exists_norm_le
  exact Integrable.of_bound hF.aestronglyMeasurable M (ae_of_all _ fun k => hM _ ⟨k, rfl⟩)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem integrable_torus_prod {F : Langlands.GeneralLinear N ℝ → E} (hF : Continuous F)
    (L : List (Slot N)) :
    Integrable (fun p : unitaryCompact ℝ N × (Fin L.length → ℝ) =>
      F (torusElem L p.2 * (p.1 : Langlands.GeneralLinear N ℝ)))
      ((haarK N).prod (torusMeasure L.length)) := by
  have hK : Continuous fun k : unitaryCompact ℝ N => F k := hF.comp continuous_subtype_val
  obtain ⟨M, hM⟩ := (isCompact_range hK).isBounded.exists_norm_le
  refine Integrable.of_bound ?_ M (ae_of_all _ fun p => ?_)
  · exact (hF.comp (((continuous_torusElem L).comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst))).aestronglyMeasurable
  · exact hM _ ⟨⟨torusElem L p.2 * p.1, mul_mem (torusElem_mem_unitaryCompact L p.2) p.1.2⟩, rfl⟩

/-- Averaging over the torus of the induction blocks does not change an integral over `O(N)`:
`∫_{O(N)} ∫_θ F(τ_θ κ) dθ dκ = |T| ∫_{O(N)} F(κ) dκ`. -/
theorem integral_torus_haarK {F : Langlands.GeneralLinear N ℝ → E} (hF : Continuous F)
    (L : List (Slot N)) :
    ∫ κ : unitaryCompact ℝ N, (∫ θ, F (torusElem L θ * (κ : Langlands.GeneralLinear N ℝ))
        ∂torusMeasure L.length) ∂haarK N =
      (torusMeasure L.length).real Set.univ • ∫ κ, F κ ∂haarK N := by
  rw [integral_integral_swap (integrable_torus_prod hF L)]
  have h1 : ∀ θ : Fin L.length → ℝ,
      ∫ κ : unitaryCompact ℝ N, F (torusElem L θ * (κ : Langlands.GeneralLinear N ℝ)) ∂haarK N =
        ∫ κ, F κ ∂haarK N := fun θ =>
    integral_mul_left_eq_self (μ := haarK N) (fun κ : unitaryCompact ℝ N => F κ)
      ⟨torusElem L θ, torusElem_mem_unitaryCompact L θ⟩
  simp only [h1]
  rw [integral_const]

end Torus

/-! ## The comparison function -/

section Comparison

variable {N : ℕ}

theorem expFun_eq_ofReal (e : ℕ → ℝ) {x : Langlands.GeneralLinear N ℝ}
    {b κ : Matrix (Fin N) (Fin N) ℝ} (hb : b.IsUpperTriangular) (hd : ∀ l, b l l ≠ 0)
    (hκ : κ ∈ Matrix.unitaryGroup (Fin N) ℝ) (hx : (x : Matrix (Fin N) (Fin N) ℝ) = b * κ) :
    expFun N e x = ((∏ l : Fin N, |b l l| ^ (e l + ((N : ℝ) - 1) / 2 - ((l : ℕ) : ℝ)) : ℝ) : ℂ) := by
  rw [expFun, extension_eq _ _ hb hd hκ hx, mul_one, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Complex.ofReal_cpow (abs_nonneg _)]
  congr 1
  simp only [shiftedExponent]
  push_cast
  ring

theorem norm_expFun_eq (e : ℕ → ℝ) {x : Langlands.GeneralLinear N ℝ}
    {b κ : Matrix (Fin N) (Fin N) ℝ} (hb : b.IsUpperTriangular) (hd : ∀ l, b l l ≠ 0)
    (hκ : κ ∈ Matrix.unitaryGroup (Fin N) ℝ) (hx : (x : Matrix (Fin N) (Fin N) ℝ) = b * κ) :
    ‖expFun N e x‖ = ∏ l : Fin N, |b l l| ^ (e l + ((N : ℝ) - 1) / 2 - ((l : ℕ) : ℝ)) := by
  rw [expFun_eq_ofReal e hb hd hκ hx, Complex.norm_real,
    Real.norm_of_nonneg (Finset.prod_nonneg fun l _ => Real.rpow_nonneg (abs_nonneg _) _)]

/-- The comparison function takes positive real values. -/
theorem expFun_eq_norm (e : ℕ → ℝ) (x : Langlands.GeneralLinear N ℝ) :
    expFun N e x = ((‖expFun N e x‖ : ℝ) : ℂ) := by
  obtain ⟨a, u, k, hk, rfl⟩ := exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact x
  have hb := isUpperTriangular_diagonal_mul a u
  have hd : ∀ l, (Matrix.diagonal (fun l => (a l : ℝ)) *
      ((u : Langlands.GeneralLinear N ℝ) : Matrix (Fin N) (Fin N) ℝ)) l l ≠ 0 := fun l => by
    rw [diagonal_mul_apply_self]
    exact (a l).ne_zero
  have hx : (((Iwasawa.diagonalUnits a : Langlands.GeneralLinear N ℝ) *
      (u : Langlands.GeneralLinear N ℝ) * k : Langlands.GeneralLinear N ℝ) :
        Matrix (Fin N) (Fin N) ℝ) = (Matrix.diagonal (fun l => (a l : ℝ)) *
      ((u : Langlands.GeneralLinear N ℝ) : Matrix (Fin N) (Fin N) ℝ)) *
        (k : Matrix (Fin N) (Fin N) ℝ) := rfl
  rw [norm_expFun_eq e hb hd hk hx, expFun_eq_ofReal e hb hd hk hx]

theorem prod_abs_pow_eq (b : Matrix (Fin N) (Fin N) ℝ) :
    ∏ l : Fin N, |b l l| ^ (l : ℕ) = ∏ i : Fin N, |diagonalTail ((i : ℕ) + 1) b| := by
  have h1 : ∀ i : Fin N, |diagonalTail ((i : ℕ) + 1) b| =
      ∏ l : Fin N, if i < l then |b l l| else 1 := by
    intro i
    rw [diagonalTail, Finset.abs_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases h : i < l
    · rw [ite_eq_left h, ite_eq_left (by rw [Fin.lt_def] at h; omega)]
    · rw [ite_eq_right h, ite_eq_right (by rw [Fin.lt_def] at h; omega), abs_one]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_gt_eq_Iio, Fin.card_Iio]

theorem one_le_prod_abs_pow {b κ : Matrix (Fin N) (Fin N) ℝ} (hb : b.IsUpperTriangular)
    (hκ : κ * κᵀ = 1) (h1 : ∀ i : ℕ, 1 ≤ GramFormula.gram i (b * κ)) :
    1 ≤ ∏ l : Fin N, |b l l| ^ (l : ℕ) := by
  rw [prod_abs_pow_eq]
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin N => (1 : ℝ))
    (g := fun i => |diagonalTail ((i : ℕ) + 1) b|) (fun _ _ => zero_le_one) (fun i _ => by
      have := h1 ((i : ℕ) + 1)
      rw [gram_mul hb hκ] at this
      exact (one_le_sq_iff_one_le_abs _).mp this)
  simpa using h

/-- **Comparison of exponents.** If all Gram determinants of `x` are at least `1`, then raising
the exponents by `δ l` (`δ ≥ 0`) does not decrease `|expFun N e x|`. -/
theorem norm_expFun_le_add (e : ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {x : Langlands.GeneralLinear N ℝ}
    (hx : ∀ i : ℕ, 1 ≤ GramFormula.gram i (x : Matrix (Fin N) (Fin N) ℝ)) :
    ‖expFun N e x‖ ≤ ‖expFun N (fun l => e l + δ * l) x‖ := by
  obtain ⟨a, u, k, hk, rfl⟩ := exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact x
  set b : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun l => (a l : ℝ)) *
    ((u : Langlands.GeneralLinear N ℝ) : Matrix (Fin N) (Fin N) ℝ) with hbdef
  have hb : b.IsUpperTriangular := isUpperTriangular_diagonal_mul a u
  have hd : ∀ l, b l l ≠ 0 := fun l => by
    rw [hbdef, diagonal_mul_apply_self]
    exact (a l).ne_zero
  have hxm : (((Iwasawa.diagonalUnits a : Langlands.GeneralLinear N ℝ) *
      (u : Langlands.GeneralLinear N ℝ) * k : Langlands.GeneralLinear N ℝ) :
        Matrix (Fin N) (Fin N) ℝ) = b * (k : Matrix (Fin N) (Fin N) ℝ) := rfl
  have hk' := mul_transpose_eq_one_of_mem hk
  rw [norm_expFun_eq e hb hd hk hxm, norm_expFun_eq _ hb hd hk hxm]
  have hone : 1 ≤ ∏ l : Fin N, |b l l| ^ (l : ℕ) :=
    one_le_prod_abs_pow hb hk' fun i => hxm ▸ hx i
  calc ∏ l : Fin N, |b l l| ^ (e l + ((N : ℝ) - 1) / 2 - ((l : ℕ) : ℝ))
      ≤ (∏ l : Fin N, |b l l| ^ (e l + ((N : ℝ) - 1) / 2 - ((l : ℕ) : ℝ))) *
          (∏ l : Fin N, |b l l| ^ (l : ℕ)) ^ δ :=
        le_mul_of_one_le_right
          (Finset.prod_nonneg fun l _ => Real.rpow_nonneg (abs_nonneg _) _)
          (Real.one_le_rpow hone hδ)
    _ = ∏ l : Fin N, |b l l| ^ ((e l + δ * ((l : ℕ) : ℝ)) + ((N : ℝ) - 1) / 2 -
          ((l : ℕ) : ℝ)) := by
        rw [← Real.finsetProd_rpow _ _ (fun l _ => pow_nonneg (abs_nonneg _) _),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        have hpos : 0 < |b l l| := abs_pos.mpr (hd l)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
        congr 1
        ring

/-- If `κ κᵀ = 1` and `v_r^2 ≥ 1` for all `r`, every Gram determinant of `κ diag(v)` is at
least `1`: the padded Gram matrix is `1 + Cᵀ C`. -/
theorem one_le_gram_mul_diagonal {κ : Matrix (Fin N) (Fin N) ℝ} (hκ : κ * κᵀ = 1)
    {v : Fin N → ℝ} (hv : ∀ r, 1 ≤ v r ^ 2) (j : ℕ) :
    1 ≤ GramFormula.gram j (κ * Matrix.diagonal v) := by
  set C : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r p =>
    if j ≤ (p : ℕ) then Real.sqrt (v r ^ 2 - 1) * κ p r else 0 with hCdef
  have hx : κ * Matrix.diagonal v = Matrix.of fun p r => κ p r * v r := by
    ext p r
    rw [Matrix.mul_diagonal, Matrix.of_apply]
  have hP : GramFormula.paddedGram j (κ * Matrix.diagonal v) = 1 + (1 : ℝ) • (Cᵀ * C) := by
    ext p q
    rw [hx]
    simp only [GramFormula.paddedGram, Matrix.of_apply, Matrix.add_apply, one_smul,
      Matrix.mul_apply, Matrix.transpose_apply, hCdef]
    by_cases hp : j ≤ (p : ℕ)
    · by_cases hq : j ≤ (q : ℕ)
      · rw [ite_eq_left ⟨hp, hq⟩]
        have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) p q = ∑ r, κ p r * κ q r := by
          rw [← hκ, Matrix.mul_apply]
          rfl
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [ite_eq_left hp, ite_eq_left hq]
        have hs := Real.mul_self_sqrt (show 0 ≤ v r ^ 2 - 1 by linarith [hv r])
        linear_combination (-(κ p r * κ q r)) * hs
      · rw [ite_eq_right (fun h => hq h.2)]
        simp [hq]
    · rw [ite_eq_right (fun h => hp h.1)]
      simp [hp]
  rw [GramFormula.gram, hP]
  exact RealBlockLimit.one_le_det (RealBlockLimit.posSemidef_transpose_mul_self C) zero_le_one

theorem one_le_gram_mul_scaleGL {c : ℕ} {sz : Fin c → ℕ} {s : ℝ} (hs0 : 0 < s) (hs : 1 ≤ s)
    (κ : unitaryCompact ℝ (∑ i, sz i)) (j : ℕ) :
    1 ≤ GramFormula.gram j ((((κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) * scaleGL sz hs0 :
      Langlands.GeneralLinear (∑ i, sz i) ℝ)) : Matrix (Fin (∑ i, sz i)) (Fin (∑ i, sz i)) ℝ) := by
  rw [Units.val_mul, scaleGL_val]
  exact one_le_gram_mul_diagonal (mul_transpose_eq_one_of_mem κ.2)
    (fun r => one_le_pow₀ (one_le_pow₀ hs)) j

end Comparison

/-! ## The torus bound integrated over `O(N)` -/

section Integrated

variable {N : ℕ}

/-- **Integrated comparison.** `|∫_{O(N)} u(κ g) w(κ) dκ| ≤ C ∫_{O(N)} |expFun N (-t) (κ g)| dκ`
for all `g`, with `t = realPositionBlockExponent ds`. -/
theorem exists_norm_integral_le {ds : List RealBlock} (hN : realRank ds = N)
    {u w : Langlands.GeneralLinear N ℝ → ℂ}
    (hu : u ∈ kFiniteFunctions (principalSeries ℝ N (dualChar (realPositionCharacter ds)))
      (unitaryCompact ℝ N))
    (hw : w ∈ kFiniteFunctions (realStandardModule N ds) (unitaryCompact ℝ N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Langlands.GeneralLinear N ℝ,
      ‖∫ κ, u ((κ : Langlands.GeneralLinear N ℝ) * g) * w κ ∂haarK N‖ ≤
        C * ∫ κ, ‖expFun N (fun l => -realPositionBlockExponent ds l)
          ((κ : Langlands.GeneralLinear N ℝ) * g)‖ ∂haarK N := by
  obtain ⟨C, hC⟩ := realInducedStandardBound N ds hN u hu w hw
  set L := slots ds N with hLdef
  set T := (torusMeasure L.length).real Set.univ with hTdef
  have hT : 0 < T := torusMeasure_real_pos _
  have huc : Continuous u := hu.1.1.continuous
  have hwc : Continuous w := (realStandardModule_le_principalSeries _ ds hw.1).1.continuous
  set E1 := expFun N (fun l => -realPositionBlockExponent ds l) with hE1def
  have hE1 : Continuous E1 := (contMDiff_expFun _ _).continuous
  have hE2c : Continuous (expFun N (realPositionBlockExponent ds)) :=
    (contMDiff_expFun _ _).continuous
  refine ⟨max C 0, le_max_right _ _, fun g => ?_⟩
  have hF : Continuous fun x : Langlands.GeneralLinear N ℝ => u (x * g) * w x :=
    (huc.comp (continuous_id.mul continuous_const)).mul hwc
  have hG : Continuous fun x : Langlands.GeneralLinear N ℝ => ‖E1 (x * g)‖ :=
    continuous_norm.comp (hE1.comp (continuous_id.mul continuous_const))
  have h2 : ∀ κ : unitaryCompact ℝ N,
      ‖∫ θ, u (torusElem L θ * (κ : Langlands.GeneralLinear N ℝ) * g) *
          w (torusElem L θ * (κ : Langlands.GeneralLinear N ℝ)) ∂torusMeasure L.length‖ ≤
        max C 0 * ∫ θ, ‖E1 (torusElem L θ * (κ : Langlands.GeneralLinear N ℝ) * g)‖
          ∂torusMeasure L.length := by
    intro κ
    have hb := hC ((κ : Langlands.GeneralLinear N ℝ) * g) κ
    rw [coeffs_eq_integral (F := fun x => u (x * ((κ : Langlands.GeneralLinear N ℝ) * g)) *
        w (x * (κ : Langlands.GeneralLinear N ℝ))) ((huc.comp (continuous_id.mul continuous_const)).mul
          (hwc.comp (continuous_id.mul continuous_const))) L 1,
      coeffs_eq_integral (F := fun x => E1 (x * ((κ : Langlands.GeneralLinear N ℝ) * g)) *
        expFun N (realPositionBlockExponent ds) (x * (κ : Langlands.GeneralLinear N ℝ)))
        ((hE1.comp (continuous_id.mul continuous_const)).mul
          (hE2c.comp (continuous_id.mul continuous_const))) L 1] at hb
    have hE2 : ∀ θ, expFun N (realPositionBlockExponent ds)
        (torusElem L θ * (κ : Langlands.GeneralLinear N ℝ)) = 1 := fun θ => by
      have := expFun_mul N (realPositionBlockExponent ds) 1
        (mul_mem (torusElem_mem_unitaryCompact L θ) κ.2)
      rw [one_mul, expFun_one] at this
      exact this
    simp only [mul_one] at hb
    simp only [hE2, mul_one] at hb
    simp only [mul_assoc] at hb ⊢
    calc _ ≤ C * ‖∫ θ, E1 (torusElem L θ * ((κ : Langlands.GeneralLinear N ℝ) * g))
          ∂torusMeasure L.length‖ := hb
      _ ≤ max C 0 * ‖∫ θ, E1 (torusElem L θ * ((κ : Langlands.GeneralLinear N ℝ) * g))
          ∂torusMeasure L.length‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (le_max_right _ _)
  have hint : Integrable (fun κ : unitaryCompact ℝ N => max C 0 *
      ∫ θ, ‖E1 (torusElem L θ * (κ : Langlands.GeneralLinear N ℝ) * g)‖
        ∂torusMeasure L.length) (haarK N) :=
    ((integrable_torus_prod hG L).integral_prod_left).const_mul (max C 0)
  have key : T * ‖∫ κ, u ((κ : Langlands.GeneralLinear N ℝ) * g) * w κ ∂haarK N‖ ≤
      T * (max C 0 * ∫ κ, ‖E1 ((κ : Langlands.GeneralLinear N ℝ) * g)‖ ∂haarK N) := by
    calc T * ‖∫ κ, u ((κ : Langlands.GeneralLinear N ℝ) * g) * w κ ∂haarK N‖
        = ‖∫ κ : unitaryCompact ℝ N, (∫ θ, u (torusElem L θ * (κ : Langlands.GeneralLinear N ℝ) *
            g) * w (torusElem L θ * (κ : Langlands.GeneralLinear N ℝ)) ∂torusMeasure L.length)
            ∂haarK N‖ := by
          rw [integral_torus_haarK hF L, norm_smul, Real.norm_of_nonneg hT.le]
      _ ≤ ∫ κ : unitaryCompact ℝ N, max C 0 *
            ∫ θ, ‖E1 (torusElem L θ * (κ : Langlands.GeneralLinear N ℝ) * g)‖
              ∂torusMeasure L.length ∂haarK N :=
          norm_integral_le_of_norm_le hint (ae_of_all _ h2)
      _ = max C 0 * (T * ∫ κ, ‖E1 ((κ : Langlands.GeneralLinear N ℝ) * g)‖ ∂haarK N) := by
          rw [integral_const_mul, integral_torus_haarK hG L, smul_eq_mul]
      _ = T * (max C 0 * ∫ κ, ‖E1 ((κ : Langlands.GeneralLinear N ℝ) * g)‖ ∂haarK N) := by
          ring
  exact le_of_mul_le_mul_left key hT

end Integrated

/-! ## An auxiliary principal series of characters -/

section Aux

variable {N : ℕ}

/-- The list of the characters `|·|^{t_0}, …, |·|^{t_{N-1}}`. -/
def auxList (N : ℕ) (t : ℕ → ℝ) : List RealBlock :=
  (List.ofFn fun l : Fin N => RealJacquetFrobenius.charData 0 (t l : ℂ)).map
    RealBlock.character

theorem blockExponent_map_character :
    ∀ (cs : List RealCharacterData) (i : ℕ) (hi : i < cs.length),
      realPositionBlockExponent (cs.map RealBlock.character) i = cs[i].exponent.re
  | [], _, hi => by simp at hi
  | c :: cs, 0, _ => by simp [realPositionBlockExponent]
  | c :: cs, i + 1, hi => by
      simp only [List.map_cons, realPositionBlockExponent, List.getElem_cons_succ]
      exact blockExponent_map_character cs i (by simpa using hi)

theorem positionExponent_map_character :
    ∀ (cs : List RealCharacterData) (i : ℕ) (hi : i < cs.length),
      realPositionExponent (cs.map RealBlock.character) i = cs[i].exponent
  | [], _, hi => by simp at hi
  | c :: cs, 0, _ => by simp [realPositionExponent]
  | c :: cs, i + 1, hi => by
      simp only [List.map_cons, realPositionExponent, List.getElem_cons_succ]
      exact positionExponent_map_character cs i (by simpa using hi)

theorem realRank_auxList (t : ℕ → ℝ) : realRank (auxList N t) = N := by
  simp [auxList, realRank, RealBlock.rank, Function.comp_def]

theorem isCharacterList_auxList (t : ℕ → ℝ) : IsCharacterList (auxList N t) := by
  intro b hb
  simp only [auxList, List.mem_map] at hb
  obtain ⟨c, -, rfl⟩ := hb
  exact ⟨c, rfl⟩

theorem blockExponent_auxList (t : ℕ → ℝ) {l : ℕ} (hl : l < N) :
    realPositionBlockExponent (auxList N t) l = t l := by
  rw [auxList, blockExponent_map_character _ l (by simpa using hl)]
  simp [RealJacquetFrobenius.charData]

theorem positionExponent_auxList (t : ℕ → ℝ) {l : ℕ} (hl : l < N) :
    realPositionExponent (auxList N t) l = (t l : ℂ) := by
  rw [auxList, positionExponent_map_character _ l (by simpa using hl)]
  simp [RealJacquetFrobenius.charData]

theorem positionCharacter_auxList (t : ℕ → ℝ) {l : ℕ} (hl : l < N) (x : ℝˣ) :
    realPositionCharacter (auxList N t) l x = absChar t l x := by
  rw [auxList, RealJacquetFrobenius.realPositionCharacter_map_character _ l
    (by simpa using hl)]
  simp only [List.getElem_ofFn]
  rw [RealJacquetFrobenius.charData_character_apply, RealJacquetFrobenius.charFun, absChar]
  simp

theorem mem_principalSeries_of_eq {χ χ' : ℕ → ℝˣ → ℂ} (h : ∀ l < N, χ l = χ' l)
    {f : Langlands.GeneralLinear N ℝ → ℂ} (hf : f ∈ principalSeries ℝ N χ) :
    f ∈ principalSeries ℝ N χ' := by
  have hc : principalSeriesCharacter ℝ N χ = principalSeriesCharacter ℝ N χ' :=
    funext fun a => Finset.prod_congr rfl fun i _ => by rw [h i i.2]
  exact ⟨hf.1, fun a u g => by rw [hf.2 a u g, hc]⟩

theorem expFun_mem_kFiniteVectors (e : ℕ → ℝ) :
    expFun N e ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N ℝ))
      (unitaryCompact ℝ N) := by
  rw [mem_kFiniteVectors_iff]
  have : Set.range (fun k : unitaryCompact ℝ N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N ℝ)
        (k : Langlands.GeneralLinear N ℝ) (expFun N e)) ⊆ {expFun N e} := by
    rintro _ ⟨k, rfl⟩
    exact Set.mem_singleton_iff.mpr (funext fun x => expFun_mul N e x k.2)
  exact FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton _).subset this)

theorem expFun_neg_mem_auxList (t : ℕ → ℝ) :
    expFun N (fun l => -t l) ∈ kFiniteFunctions
      (principalSeries ℝ N (dualChar (realPositionCharacter (auxList N t))))
      (unitaryCompact ℝ N) := by
  refine ⟨mem_principalSeries_of_eq (fun l hl => funext fun x => ?_) (expFun_mem N _),
    expFun_mem_kFiniteVectors _⟩
  rw [dualChar, positionCharacter_auxList t hl, absChar, absChar, ← Complex.cpow_neg]
  push_cast
  rfl

theorem expFun_mem_auxList (t : ℕ → ℝ) :
    expFun N t ∈ kFiniteFunctions (realStandardModule N (auxList N t)) (unitaryCompact ℝ N) := by
  rw [realStandardModule_eq (isCharacterList_auxList t)]
  exact ⟨mem_principalSeries_of_eq (fun l hl => funext fun x =>
    (positionCharacter_auxList t hl x).symm) (expFun_mem N t), expFun_mem_kFiniteVectors _⟩

end Aux

/-! ## The upper bounds -/

section Upper

variable {c : ℕ} {sz : Fin c → ℕ}

/-- **Upper bound for the comparison function.** If `t` strictly decreases on the positions,
`∫_{O(N)} |expFun N (-t) (κ d_{n+1})| dκ ≤ B (n+1)^{scaleExponent sz t}` for large `n`. -/
theorem exists_upper_expFun (hT1 : RealLeviChartIntegrableStatement)
    (hT3 : RealLeviParabolicIntegrationStatement) {t : ℕ → ℝ}
    (ht : ∀ p q : Fin (∑ i, sz i), p < q → t q < t p) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      ∫ κ, ‖expFun (∑ i, sz i) (fun l => -t l)
          ((κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) * scaleGL sz (cast_add_one_pos n))‖
          ∂haarK (∑ i, sz i) ≤
        B * ((n : ℝ) + 1) ^ scaleExponent sz t := by
  have hN : realRank (auxList (∑ i, sz i) t) = ∑ i, sz i := realRank_auxList t
  have hbe : ∀ p : Fin (∑ i, sz i),
      realPositionBlockExponent (auxList (∑ i, sz i) t) p = t p :=
    fun p => blockExponent_auxList t p.2
  have hanti : ∀ p q : Fin (∑ i, sz i), p ≤ q →
      realPositionBlockExponent (auxList (∑ i, sz i) t) q ≤
        realPositionBlockExponent (auxList (∑ i, sz i) t) p := by
    intro p q hpq
    rw [hbe, hbe]
    rcases hpq.lt_or_eq with h | h
    · exact (ht p q h).le
    · rw [h]
  have hstrict : ∀ p q : Fin (∑ i, sz i), cls sz p < cls sz q →
      realPositionBlockExponent (auxList (∑ i, sz i) t) q <
        realPositionBlockExponent (auxList (∑ i, sz i) t) p := by
    intro p q h
    rw [hbe, hbe]
    exact ht p q (RealLeviChart.lt_of_cls_lt sz h)
  obtain ⟨B, hB⟩ := exists_upper hT1 hT3 hN hanti hstrict (expFun_neg_mem_auxList t)
    (expFun_mem_auxList t)
  refine ⟨B, hB.mono fun n hn => ?_⟩
  have hE : ∀ κ : unitaryCompact ℝ (∑ i, sz i),
      expFun (∑ i, sz i) t (κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) = 1 := fun κ => by
    have := expFun_mul (∑ i, sz i) t 1 κ.2
    rwa [one_mul, expFun_one] at this
  have hnorm : ‖scaleChar sz (realPositionCharacter (auxList (∑ i, sz i) t))
      (cast_add_one_pos n)‖ = ((n : ℝ) + 1) ^ scaleExponent sz t := by
    rw [norm_scaleChar (isSignedPower _)]
    congr 1
    unfold scaleExponent
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [positionExponent_auxList t p.2, Complex.ofReal_re]
  have hint : ∫ κ, ‖expFun (∑ i, sz i) (fun l => -t l)
        ((κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) * scaleGL sz (cast_add_one_pos n))‖
        ∂haarK (∑ i, sz i) =
      ‖∫ κ, expFun (∑ i, sz i) (fun l => -t l)
        ((κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) * scaleGL sz (cast_add_one_pos n)) *
          expFun (∑ i, sz i) t κ ∂haarK (∑ i, sz i)‖ := by
    simp only [hE, mul_one]
    conv_rhs => rw [integral_congr_ae (ae_of_all _ fun κ => expFun_eq_norm _ _)]
    rw [integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  rw [hint, ← hnorm]
  exact hn

/-- **Upper bound along the central scaling.** Let the block exponents
`t = realPositionBlockExponent ds` be nonincreasing on the positions. For every `δ > 0`,
`|∫_{O(N)} u(κ d_{n+1}) w(κ) dκ| ≤ B (n+1)^{scaleExponent sz (t - δ ·)}` for large `n`. -/
theorem exists_upper_ds (hT1 : RealLeviChartIntegrableStatement)
    (hT3 : RealLeviParabolicIntegrationStatement) {ds : List RealBlock}
    (hN : realRank ds = ∑ i, sz i)
    (hanti : ∀ p q : Fin (∑ i, sz i), p ≤ q →
      realPositionBlockExponent ds q ≤ realPositionBlockExponent ds p)
    {u w : Langlands.GeneralLinear (∑ i, sz i) ℝ → ℂ}
    (hu : u ∈ kFiniteFunctions (principalSeries ℝ (∑ i, sz i)
      (dualChar (realPositionCharacter ds))) (unitaryCompact ℝ (∑ i, sz i)))
    (hw : w ∈ kFiniteFunctions (realStandardModule (∑ i, sz i) ds)
      (unitaryCompact ℝ (∑ i, sz i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖∫ κ, u ((κ : Langlands.GeneralLinear (∑ i, sz i) ℝ) * scaleGL sz (cast_add_one_pos n)) *
          w κ ∂haarK (∑ i, sz i)‖ ≤
        B * ((n : ℝ) + 1) ^
          scaleExponent sz (fun l => realPositionBlockExponent ds l - δ * l) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_integral_le hN hu hw
  have ht' : ∀ p q : Fin (∑ i, sz i), p < q →
      realPositionBlockExponent ds q - δ * ((q : ℕ) : ℝ) <
        realPositionBlockExponent ds p - δ * ((p : ℕ) : ℝ) := by
    intro p q hpq
    have h1 := hanti p q hpq.le
    have h2 : ((p : ℕ) : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast hpq
    nlinarith
  obtain ⟨B, hB⟩ := exists_upper_expFun (sz := sz)
    (t := fun l => realPositionBlockExponent ds l - δ * l) hT1 hT3 ht'
  refine ⟨C * B, hB.mono fun n hn => ?_⟩
  refine (hC _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (integral_mono ?_ ?_ fun κ => ?_) hn) hC0
  · exact integrable_haarK (continuous_norm.comp ((contMDiff_expFun _ _).continuous.comp
      (continuous_subtype_val.mul continuous_const)))
  · exact integrable_haarK (continuous_norm.comp ((contMDiff_expFun _ _).continuous.comp
      (continuous_subtype_val.mul continuous_const)))
  · have hfun : (fun l : ℕ => -(realPositionBlockExponent ds l - δ * l)) =
        fun l => (fun l => -realPositionBlockExponent ds l) l + δ * l :=
      funext fun l => by ring
    simp only []
    rw [hfun]
    exact norm_expFun_le_add _ hδ.le
      (one_le_gram_mul_scaleGL (cast_add_one_pos n) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
        κ)

/-- If `ε (n+1)^a ≤ B (n+1)^b` for all large `n` with `ε > 0`, then `a ≤ b`. -/
theorem le_of_eventually_rpow {a b ε B : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, ε * ((n : ℝ) + 1) ^ a ≤ B * ((n : ℝ) + 1) ^ b) : a ≤ b := by
  by_contra hab
  push Not at hab
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (a - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn1, hn2⟩ := (h.and (hlim.eventually_gt_atTop (B / ε))).exists
  have hpos : 0 < (n : ℝ) + 1 := cast_add_one_pos n
  have hb : 0 < ((n : ℝ) + 1) ^ b := Real.rpow_pos_of_pos hpos b
  have hsplit : ((n : ℝ) + 1) ^ a = ((n : ℝ) + 1) ^ (a - b) * ((n : ℝ) + 1) ^ b := by
    rw [← Real.rpow_add hpos, sub_add_cancel]
  rw [div_lt_iff₀ hε] at hn2
  rw [hsplit] at hn1
  have h3 := mul_lt_mul_of_pos_right hn2 hb
  have h4 : ε * (((n : ℝ) + 1) ^ (a - b) * ((n : ℝ) + 1) ^ b) =
      ((n : ℝ) + 1) ^ (a - b) * ε * ((n : ℝ) + 1) ^ b := by ring
  linarith

theorem scaleExponent_sub (t : ℕ → ℝ) (δ : ℝ) :
    scaleExponent sz (fun l => t l - δ * l) =
      scaleExponent sz t + δ * ∑ p : Fin (∑ i, sz i), ((cls sz p : ℕ) : ℝ) * ((p : ℕ) : ℝ) := by
  unfold scaleExponent
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

end Upper

end RealLanglandsDominance

end Langlands.Archimedean
