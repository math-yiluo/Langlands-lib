import Langlands.Global.Hecke.ConeMellin
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The poles of the dyadic Mellin continuation for a homogeneous weight

Let `T` be theta data on a dyadic cone `D` (module `Langlands.Global.Hecke.ConeMellin`) and
suppose that the weight is homogeneous of complex degree `e`:
`T.χ (r • x) = exp (e log r) T.χ x` for every `x` in the cone and every real `r > 0`, and
`T.l = exp (e log 2)`. With `n = dim E`, the ratio of consecutive shell integrals is
`T.ratio w = exp ((e + n w) log 2)`.

The geometric sum `T.Itilde w = (1 - (T.ratio w)⁻¹)⁻¹ T.J w` has a possible simple pole at every
zero of `1 - (T.ratio w)⁻¹`, that is at every `w` with `(e + n w) log 2 ∈ 2πiℤ`. At the zeros
with `e + n w ≠ 0` the shell integral `T.J` vanishes (`ThetaData.J_eq_zero`), so the germ is
regular there: `T.Itilde` agrees on a punctured neighbourhood of every `w₀` with `e + n w₀ ≠ 0`
with a function holomorphic at `w₀` (`ThetaData.exists_analyticAt_eventuallyEq`). At
`w₀ = -e / n` it has at most a simple pole: on a punctured neighbourhood of `w₀` the expression
`(w - w₀) T.Itilde w` agrees with a function holomorphic at `w₀` whose value there is
`T.J w₀ / (n log 2)` (`ThetaData.exists_analyticAt_sub_mul_eventuallyEq`). The pole is genuine
exactly when `T.J w₀ ≠ 0`. Both statements concern germs on punctured neighbourhoods: at a
zero of `1 - (T.ratio w)⁻¹` the definition gives `T.Itilde w = 0` (as `0⁻¹ = 0`), which in
general is not the value of the holomorphic extension.
-/

open MeasureTheory Set Filter Module
open scoped Topology

noncomputable section

namespace Langlands.Global.Hecke

namespace DyadicCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  (D : DyadicCone E)

/-- The shell `a < N ≤ b` of the cone. -/
def shell (a b : ℝ) : Set E := {x | x ∈ D.C ∧ a < D.N x ∧ D.N x ≤ b}

lemma measurableSet_shell (a b : ℝ) : MeasurableSet (D.shell a b) :=
  D.measurableSet_C.inter ((measurableSet_lt measurable_const D.measurable_N).inter
    (measurableSet_le D.measurable_N measurable_const))

lemma smul_mem_C_iff {x : E} {r : ℝ} (hr : 0 < r) : r • x ∈ D.C ↔ x ∈ D.C := by
  refine ⟨fun h => ?_, fun h => D.smul_mem x h r hr⟩
  have := D.smul_mem _ h r⁻¹ (inv_pos.mpr hr)
  rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this

lemma smul_mem_shell_iff {r : ℝ} (hr : 0 < r) (a b : ℝ) (y : E) :
    r • y ∈ D.shell (r ^ finrank ℝ E * a) (r ^ finrank ℝ E * b) ↔ y ∈ D.shell a b := by
  have hp : 0 < r ^ finrank ℝ E := pow_pos hr _
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hy := (D.smul_mem_C_iff hr).mp h1
    rw [D.N_smul y hy r hr] at h2 h3
    exact ⟨hy, lt_of_mul_lt_mul_left h2 hp.le, le_of_mul_le_mul_left h3 hp⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨D.smul_mem y h1 r hr, ?_, ?_⟩ <;> rw [D.N_smul y h1 r hr]
    · exact mul_lt_mul_of_pos_left h2 hp
    · exact mul_le_mul_of_nonneg_left h3 hp.le

lemma shell_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    D.shell a b ∪ D.shell b c = D.shell a c := by
  ext x
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, h2, h3.trans hbc⟩
    · exact ⟨h1, hab.trans_lt h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rcases le_or_gt (D.N x) b with h | h
    · exact Or.inl ⟨h1, h2, h⟩
    · exact Or.inr ⟨h1, h, h3⟩

lemma disjoint_shell (a b c : ℝ) : Disjoint (D.shell a b) (D.shell b c) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, _, h⟩ ⟨_, h', _⟩
  exact absurd h (not_le.mpr h')

lemma shell_subset {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    D.shell a b ⊆ D.shell a' b' :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1, ha.trans_lt h2, h3.trans hb⟩

/-- The first dyadic shell is the shell `2^(-n) < N ≤ 1`. -/
lemma piece_zero_eq_shell : D.piece 0 = D.shell ((2 : ℝ) ^ finrank ℝ E)⁻¹ 1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := D.bounds_of_mem_piece_zero hx
    have hN := D.pos x hx.1
    refine ⟨hx.1, ?_, (Real.log_nonpos_iff hN.le).mp h2⟩
    rw [← Real.log_lt_log_iff (by positivity) hN, Real.log_inv, Real.log_pow]
    linarith
  · rintro ⟨h1, h2, h3⟩
    have hN := D.pos x h1
    refine ⟨h1, ?_⟩
    unfold level
    rw [Int.ceil_eq_iff]
    have hn := D.finrank_mul_log_two_pos
    constructor
    · rw [Int.cast_zero, zero_sub, lt_div_iff₀ hn]
      have := Real.log_lt_log (by positivity) h2
      rw [Real.log_inv, Real.log_pow] at this
      linarith
    · rw [Int.cast_zero, div_le_iff₀ hn, zero_mul]
      exact Real.log_nonpos hN.le h3

lemma indicator_shell_smul {F : Type*} [Zero F] (h : E → F) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    (fun y => (D.shell (r ^ finrank ℝ E * a) (r ^ finrank ℝ E * b)).indicator h (r • y)) =
      (D.shell a b).indicator (fun y => h (r • y)) := by
  ext y
  by_cases hy : y ∈ D.shell a b
  · rw [indicator_of_mem hy, indicator_of_mem ((D.smul_mem_shell_iff hr a b y).mpr hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt (D.smul_mem_shell_iff hr a b y).mp hy)]

variable [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Change of variables `x = r • y` on shells. -/
lemma setIntegral_shell_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E → F)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    ∫ x in D.shell (r ^ finrank ℝ E * a) (r ^ finrank ℝ E * b), h x ∂μ =
      (r ^ finrank ℝ E) • ∫ y in D.shell a b, h (r • y) ∂μ := by
  rw [← integral_indicator (D.measurableSet_shell _ _),
    ← integral_indicator (D.measurableSet_shell a b)]
  have := Measure.integral_comp_smul μ
    ((D.shell (r ^ finrank ℝ E * a) (r ^ finrank ℝ E * b)).indicator h) r
  rw [D.indicator_shell_smul h hr] at this
  rw [this, smul_smul, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), one_smul]

lemma integrableOn_shell_smul_iff {F : Type*} [NormedAddCommGroup F] (h : E → F)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    IntegrableOn h (D.shell (r ^ finrank ℝ E * a) (r ^ finrank ℝ E * b)) μ ↔
      IntegrableOn (fun y => h (r • y)) (D.shell a b) μ := by
  rw [← integrable_indicator_iff (D.measurableSet_shell _ _),
    ← integrable_indicator_iff (D.measurableSet_shell a b), ← D.indicator_shell_smul h hr,
    integrable_comp_smul_iff μ _ hr.ne']

namespace ThetaData

variable {D μ} (T : D.ThetaData μ) (e : ℂ)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- For a weight with `l = exp (e log 2)`, the shell ratio is `exp ((e + n w) log 2)`. -/
lemma ratio_eq_exp (hl : T.l = Complex.exp (Real.log 2 * e)) (w : ℂ) :
    T.ratio w = Complex.exp (Real.log 2 * (e + finrank ℝ E * w)) := by
  have hlog : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [Complex.ofReal_log zero_le_two, Complex.ofReal_ofNat]
  rw [ratio, hl, Complex.cpow_def_of_ne_zero two_ne_zero, hlog, ← Complex.exp_add]
  congr 1
  ring

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma integrand_smul
    (hχ : ∀ x ∈ D.C, ∀ r : ℝ, 0 < r → T.χ (r • x) = Complex.exp (Real.log r * e) * T.χ x)
    (w : ℂ) {x : E} (hx : x ∈ D.C) {r : ℝ} (hr : 0 < r) :
    T.χ (r • x) * (D.N (r • x) : ℂ) ^ (w - 1) =
      Complex.exp (Real.log r * (e + finrank ℝ E * w - finrank ℝ E)) *
        (T.χ x * (D.N x : ℂ) ^ (w - 1)) := by
  have hN := D.pos x hx
  rw [hχ x hx r hr, D.N_smul x hx r hr, ofReal_cpow_eq_exp (by positivity),
    ofReal_cpow_eq_exp hN, Real.log_mul (by positivity) hN.ne', Real.log_pow]
  have : (Real.log r : ℂ) * (e + finrank ℝ E * w - finrank ℝ E) =
      Real.log r * e + ((finrank ℝ E : ℝ) * Real.log r : ℝ) * (w - 1) := by
    push_cast
    ring
  rw [this, Complex.exp_add]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Integrals over shells scale by `exp ((e + n w) log r)` under `x ↦ r • x`. -/
lemma setIntegral_shell_scale
    (hχ : ∀ x ∈ D.C, ∀ r : ℝ, 0 < r → T.χ (r • x) = Complex.exp (Real.log r * e) * T.χ x)
    (w : ℂ) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    ∫ x in D.shell (r ^ finrank ℝ E * a) (r ^ finrank ℝ E * b), T.χ x * (D.N x : ℂ) ^ (w - 1) ∂μ =
      Complex.exp (Real.log r * (e + finrank ℝ E * w)) *
        ∫ x in D.shell a b, T.χ x * (D.N x : ℂ) ^ (w - 1) ∂μ := by
  rw [D.setIntegral_shell_smul μ _ hr, setIntegral_congr_fun (D.measurableSet_shell a b)
    (fun y hy => T.integrand_smul e hχ w hy.1 hr), integral_const_mul, Complex.real_smul,
    ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The spurious dyadic poles cancel.** At a zero `w` of `1 - (T.ratio w)⁻¹` other than
`e + n w = 0`, the shell integral `T.J w` vanishes. -/
theorem J_eq_zero
    (hχ : ∀ x ∈ D.C, ∀ r : ℝ, 0 < r → T.χ (r • x) = Complex.exp (Real.log r * e) * T.χ x)
    {w : ℂ} (h1 : Complex.exp (Real.log 2 * (e + finrank ℝ E * w)) = 1)
    (h0 : e + finrank ℝ E * w ≠ 0) : T.J w = 0 := by
  set n := finrank ℝ E with hn_def
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr D.rank_pos
  set z := e + (n : ℂ) * w with hz_def
  set Φ : E → ℂ := fun x => T.χ x * (D.N x : ℂ) ^ (w - 1) with hΦ_def
  set c : ℝ := ((2 : ℝ) ^ n)⁻¹ with hc_def
  have hc0 : 0 < c := by positivity
  have h2c : (2 : ℝ) ^ n * c = 1 := mul_inv_cancel₀ (by positivity)
  have hJ : T.J w = ∫ x in D.shell c 1, Φ x ∂μ := by rw [J, piece_zero_eq_shell]
  have hint0 : IntegrableOn Φ (D.shell c 1) μ := by
    rw [← piece_zero_eq_shell]
    exact T.integrableOn_piece_zero w
  -- the key identity: rescaling the first shell by `exp (t / n)` does not change `T.J w`
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ n * Real.log 2 →
      Complex.exp ((t / n : ℝ) * z) * T.J w = T.J w := by
    intro t ht0 ht1
    set r : ℝ := Real.exp (t / n) with hr_def
    have hr : 0 < r := Real.exp_pos _
    have hrn : r ^ n = Real.exp t := by
      rw [hr_def, ← Real.exp_nat_mul]
      congr 1
      field_simp
    have hρ1 : 1 ≤ r ^ n := by rw [hrn]; exact Real.one_le_exp ht0
    have hρ2 : r ^ n ≤ 2 ^ n := by
      rw [hrn, ← Real.exp_log (show (0 : ℝ) < 2 ^ n by positivity), Real.log_pow]
      exact Real.exp_le_exp.mpr ht1
    have hcρ : c * r ^ n ≤ 1 := by
      calc c * r ^ n ≤ c * 2 ^ n := mul_le_mul_of_nonneg_left hρ2 hc0.le
        _ = 1 := by rw [mul_comm, h2c]
    have hcle : c ≤ c * r ^ n := le_mul_of_one_le_right hc0.le hρ1
    have hI1 : IntegrableOn Φ (D.shell c (c * r ^ n)) μ :=
      hint0.mono_set (D.shell_subset le_rfl hcρ)
    have hI2 : IntegrableOn Φ (D.shell (c * r ^ n) 1) μ :=
      hint0.mono_set (D.shell_subset hcle le_rfl)
    have hI3 : IntegrableOn Φ (D.shell 1 (r ^ n)) μ := by
      have h := (D.integrableOn_shell_smul_iff μ Φ two_pos c (c * r ^ n)).mpr
        (IntegrableOn.congr_fun (hI1.const_mul (Complex.exp (Real.log 2 * (e + n * w - n))))
          (fun y hy => (T.integrand_smul e hχ w hy.1 two_pos).symm) (D.measurableSet_shell _ _))
      rwa [h2c, ← mul_assoc, h2c, one_mul] at h
    have hS1 : ∫ x in D.shell 1 (r ^ n), Φ x ∂μ = ∫ x in D.shell c (c * r ^ n), Φ x ∂μ := by
      have h := T.setIntegral_shell_scale e hχ w (μ := μ) two_pos c (c * r ^ n)
      rw [h2c, ← mul_assoc, h2c, one_mul, h1, one_mul] at h
      exact h
    have hS2 : ∫ x in D.shell (c * r ^ n) (r ^ n), Φ x ∂μ =
        Complex.exp ((t / n : ℝ) * z) * T.J w := by
      have h := T.setIntegral_shell_scale e hχ w (μ := μ) hr c 1
      rw [mul_comm (r ^ n) c, mul_one, hr_def, Real.log_exp] at h
      rw [h, hJ]
    have hA : ∫ x in D.shell (c * r ^ n) (r ^ n), Φ x ∂μ =
        ∫ x in D.shell (c * r ^ n) 1, Φ x ∂μ + ∫ x in D.shell 1 (r ^ n), Φ x ∂μ := by
      rw [← D.shell_union hcρ hρ1,
        setIntegral_union (D.disjoint_shell _ _ _) (D.measurableSet_shell _ _) hI2 hI3]
    have hB : T.J w = ∫ x in D.shell c (c * r ^ n), Φ x ∂μ +
        ∫ x in D.shell (c * r ^ n) 1, Φ x ∂μ := by
      rw [hJ, ← D.shell_union hcle hcρ,
        setIntegral_union (D.disjoint_shell _ _ _) (D.measurableSet_shell _ _) hI1 hI2]
    rw [← hS2, hA, hS1, hB]
    ring
  -- a small rescaling with nontrivial factor
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr h0
  set a : ℝ := ‖z‖ / n with ha_def
  have ha : 0 < a := div_pos hz hn
  set t : ℝ := min (n * Real.log 2) (Real.pi / a) with ht_def
  have ht0 : 0 < t := lt_min (mul_pos hn (Real.log_pos one_lt_two)) (div_pos Real.pi_pos ha)
  have hne : Complex.exp ((t / n : ℝ) * z) ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have hnorm : ‖((t / n : ℝ) : ℂ) * z‖ = t * a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos ht0 hn), ha_def]
      ring
    have hle : t * a ≤ Real.pi := by
      calc t * a ≤ Real.pi / a * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le
        _ = Real.pi := div_mul_cancel₀ _ ha.ne'
    rw [hk] at hnorm
    have hk' : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
    rw [hk'] at hnorm
    have hk0 : k = 0 := by
      by_contra hk0
      have h1' : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk0
      have : 2 * Real.pi ≤ Real.pi := by
        calc 2 * Real.pi ≤ |(k : ℝ)| * (2 * Real.pi) := le_mul_of_one_le_left (by positivity) h1'
          _ = t * a := hnorm
          _ ≤ Real.pi := hle
      linarith [Real.pi_pos]
    rw [hk0, Int.cast_zero, zero_mul] at hk
    rcases mul_eq_zero.mp hk with h' | h'
    · exact (div_pos ht0 hn).ne' (Complex.ofReal_eq_zero.mp h')
    · exact h0 h'
  have hk := key t ht0.le (min_le_left _ _)
  have : (Complex.exp ((t / n : ℝ) * z) - 1) * T.J w = 0 := by rw [sub_mul, hk, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma Itilde_eq (hl : T.l = Complex.exp (Real.log 2 * e)) (w : ℂ) :
    T.Itilde w = (1 - Complex.exp (-(Real.log 2 * (e + finrank ℝ E * w))))⁻¹ * T.J w := by
  rw [Itilde, T.ratio_eq_exp e hl, ← Complex.exp_neg]

lemma hasDerivAt_den (n : ℕ) (w : ℂ) :
    HasDerivAt (fun w : ℂ => 1 - Complex.exp (-(Real.log 2 * (e + n * w))))
      (Complex.exp (-(Real.log 2 * (e + n * w))) * (Real.log 2 * n)) w := by
  have h1 : HasDerivAt (fun w : ℂ => -(Real.log 2 * (e + n * w))) (-(Real.log 2 * n)) w :=
    ((((hasDerivAt_id' w).const_mul (n : ℂ)).const_add e).const_mul
      (Real.log 2 : ℂ)).neg.congr_deriv (by ring)
  convert h1.cexp.const_sub 1 using 1
  ring

lemma differentiable_den (n : ℕ) :
    Differentiable ℂ (fun w : ℂ => 1 - Complex.exp (-(Real.log 2 * (e + n * w)))) :=
  fun w => (hasDerivAt_den e n w).differentiableAt

lemma dslope_den_ne_zero {n : ℕ} (hn : 0 < n) {w₀ : ℂ}
    (h : 1 - Complex.exp (-(Real.log 2 * (e + n * w₀))) = 0) :
    dslope (fun w : ℂ => 1 - Complex.exp (-(Real.log 2 * (e + n * w)))) w₀ w₀ ≠ 0 := by
  have h' : Complex.exp (-(Real.log 2 * (e + n * w₀))) = 1 := (sub_eq_zero.mp h).symm
  rw [dslope_same, (hasDerivAt_den e n w₀).deriv, h', one_mul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne')
    (Nat.cast_ne_zero.mpr hn.ne')

/-- Away from `e + n w₀ = 0`, `T.Itilde` agrees on a punctured neighbourhood of `w₀` with a
function holomorphic at `w₀`. -/
theorem exists_analyticAt_eventuallyEq
    (hχ : ∀ x ∈ D.C, ∀ r : ℝ, 0 < r → T.χ (r • x) = Complex.exp (Real.log r * e) * T.χ x)
    (hl : T.l = Complex.exp (Real.log 2 * e)) {w₀ : ℂ} (h0 : e + finrank ℝ E * w₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g w₀ ∧ T.Itilde =ᶠ[𝓝[≠] w₀] g := by
  set Dn : ℂ → ℂ := fun w => 1 - Complex.exp (-(Real.log 2 * (e + finrank ℝ E * w))) with hDn
  have hDd : Differentiable ℂ Dn := differentiable_den e _
  have hJd : Differentiable ℂ T.J := T.J_differentiable
  have hIt : T.Itilde = fun w => (Dn w)⁻¹ * T.J w := funext (T.Itilde_eq e hl)
  rw [hIt]
  by_cases hD : Dn w₀ = 0
  · have h1 : Complex.exp (Real.log 2 * (e + finrank ℝ E * w₀)) = 1 := by
      have h' : Complex.exp (-(Real.log 2 * (e + finrank ℝ E * w₀))) = 1 :=
        (sub_eq_zero.mp hD).symm
      rw [Complex.exp_neg, inv_eq_one] at h'
      exact h'
    have hJ0 : T.J w₀ = 0 := T.J_eq_zero e hχ h1 h0
    have hdJ : Differentiable ℂ (dslope T.J w₀) :=
      fun w => ((Complex.differentiableOn_dslope univ_mem).mpr
        hJd.differentiableOn).differentiableAt univ_mem
    have hdD : Differentiable ℂ (dslope Dn w₀) :=
      fun w => ((Complex.differentiableOn_dslope univ_mem).mpr
        hDd.differentiableOn).differentiableAt univ_mem
    refine ⟨fun w => dslope T.J w₀ w / dslope Dn w₀ w,
      (hdJ.analyticAt w₀).div (hdD.analyticAt w₀) (dslope_den_ne_zero e D.rank_pos hD), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - w₀ ≠ 0 := sub_ne_zero.mpr hw
    rw [dslope_of_ne _ hw, dslope_of_ne _ hw, slope_def_field, slope_def_field, hJ0, hD,
      sub_zero, sub_zero, div_div_div_cancel_right₀ hw', div_eq_inv_mul]
  · exact ⟨fun w => (Dn w)⁻¹ * T.J w, ((hDd.analyticAt w₀).inv hD).mul (hJd.analyticAt w₀),
      EventuallyEq.rfl⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- At `w₀` with `e + n w₀ = 0`, `(w - w₀) T.Itilde w` agrees on a punctured neighbourhood of
`w₀` with a function holomorphic at `w₀` whose value there is `T.J w₀ / (n log 2)`. -/
theorem exists_analyticAt_sub_mul_eventuallyEq
    (hl : T.l = Complex.exp (Real.log 2 * e)) {w₀ : ℂ} (h0 : e + finrank ℝ E * w₀ = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g w₀ ∧ g w₀ = T.J w₀ / (Real.log 2 * finrank ℝ E) ∧
      (fun w => (w - w₀) * T.Itilde w) =ᶠ[𝓝[≠] w₀] g := by
  set Dn : ℂ → ℂ := fun w => 1 - Complex.exp (-(Real.log 2 * (e + finrank ℝ E * w))) with hDn
  have hDd : Differentiable ℂ Dn := differentiable_den e _
  have hJd : Differentiable ℂ T.J := T.J_differentiable
  have hD : Dn w₀ = 0 := by simp only [hDn, h0, mul_zero, neg_zero, Complex.exp_zero, sub_self]
  have hdD : Differentiable ℂ (dslope Dn w₀) :=
    fun w => ((Complex.differentiableOn_dslope univ_mem).mpr hDd.differentiableOn).differentiableAt
      univ_mem
  have hval : dslope Dn w₀ w₀ = Real.log 2 * finrank ℝ E := by
    rw [dslope_same, (hasDerivAt_den e _ w₀).deriv, h0, mul_zero, neg_zero, Complex.exp_zero,
      one_mul]
  refine ⟨fun w => T.J w / dslope Dn w₀ w,
    (hJd.analyticAt w₀).div (hdD.analyticAt w₀) (dslope_den_ne_zero e D.rank_pos hD), by
      simp only [hval], ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w - w₀ ≠ 0 := sub_ne_zero.mpr hw
  have hIt : T.Itilde w = (Dn w)⁻¹ * T.J w := T.Itilde_eq e hl w
  show (w - w₀) * T.Itilde w = T.J w / dslope Dn w₀ w
  rw [hIt, dslope_of_ne _ hw, slope_def_field, hD, sub_zero]
  by_cases hDw : Dn w = 0
  · rw [hDw, inv_zero, zero_mul, mul_zero, zero_div, div_zero]
  · field_simp

end ThetaData

end DyadicCone

end Langlands.Global.Hecke

end
