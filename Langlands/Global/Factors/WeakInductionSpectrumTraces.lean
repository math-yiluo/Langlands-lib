import Langlands.Global.Factors.SpectralPairLogLimitStatement
import Langlands.Global.Factors.CuspidalSatakeBoundReduction
import Langlands.Global.FiniteAdelicGL.SphericalArithmeticTransport

/-!
# First power traces of a weak induction of a Hecke character

Let `t` be a spectral system over `E` weakly induced from a Hecke character `χ` of `E'`. Outside a
finite set of places `v`, the eigenvalues `z` of `t` at `v` satisfy
`∏_z (1 - z X) = ∏_{w | v} (1 - χ_w(ϖ_w) X^(f(w|v)))`. Comparing the coefficients of `X`, and
using that all the `z` have the same absolute value, this gives
`tr(A_v) = ∑_{f(w|v) = 1} χ_w(ϖ_w)`, `tr(A_v⁻¹) = ∑_{f(w|v) = 1} χ_w(ϖ_w)⁻¹` and
`|tr(A_v^k)| |tr(A_v^(-k))| ≤ n²`. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

open Polynomial

universe uE uE'

namespace Langlands.Global.WeakInductionTraces

open Langlands.Unramified Langlands.Automorphic.Unramified.WeakInduction
open Langlands.Global.AdelicFunctoriality
open scoped NumberField

/-! ### Products of polynomials with constant coefficient one -/

/-- A product of polynomials with constant coefficient one has constant coefficient one, and
its coefficient of `X` is the sum of those of the factors. -/
theorem coeff_prod_of_coeff_zero {ι : Type*} (s : Finset ι) (p : ι → ℂ[X])
    (h0 : ∀ i ∈ s, (p i).coeff 0 = 1) :
    (∏ i ∈ s, p i).coeff 0 = 1 ∧ (∏ i ∈ s, p i).coeff 1 = ∑ i ∈ s, (p i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert j s hj ih =>
    obtain ⟨ih0, ih1⟩ := ih fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hj0 := h0 j (Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine ⟨by rw [Polynomial.mul_coeff_zero, hj0, ih0, one_mul], ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, ih1, hj0, ih0]
    simp only [zero_add]
    ring

variable {n : ℕ} {W : Type*} [Fintype W]

/-- If `∏_i (1 - z_i X) = ∏_w (1 - a_w X^(f_w))` with all `f_w ≥ 1`, then
`∑_i z_i = ∑_{f_w = 1} a_w`. -/
theorem sum_eq_of_prod_eq (z : Fin n → ℂˣ) (a : W → ℂ) (f : W → ℕ) (hf : ∀ w, 0 < f w)
    (h : ∏ i, (1 - C (z i : ℂ) * X) = ∏ w, (1 - C (a w) * X ^ f w)) :
    ∑ i, (z i : ℂ) = ∑ w ∈ Finset.univ.filter (fun w => f w = 1), a w := by
  have h1 := (coeff_prod_of_coeff_zero Finset.univ (fun i => 1 - C (z i : ℂ) * X)
    (fun i _ => by simp)).2
  have h2 := (coeff_prod_of_coeff_zero Finset.univ (fun w => 1 - C (a w) * X ^ f w)
    (fun w _ => by simp [Polynomial.coeff_X_pow, (hf w).ne])).2
  rw [h, h2] at h1
  have hl : ∀ i, (1 - C (z i : ℂ) * X).coeff 1 = -(z i : ℂ) := fun i => by
    simp [Polynomial.coeff_one]
  have hr : ∀ w, (1 - C (a w) * X ^ f w).coeff 1 = -(if f w = 1 then a w else 0) := fun w => by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hw : f w = 1
    · simp [hw]
    · simp [hw, Ne.symm hw]
  simp only [hl, hr, Finset.sum_neg_distrib, neg_inj] at h1
  rw [Finset.sum_filter]
  exact h1.symm

/-- If moreover `|a_w| = r^(f_w)` with `r > 0`, all the `z_i` have absolute value `r`. -/
theorem norm_eq_of_prod_eq (z : Fin n → ℂˣ) (a : W → ℂ) (f : W → ℕ) (hf : ∀ w, 0 < f w)
    (h : ∏ i, (1 - C (z i : ℂ) * X) = ∏ w, (1 - C (a w) * X ^ f w)) {r : ℝ} (hr : 0 < r)
    (ha : ∀ w, ‖a w‖ = r ^ f w) (i : Fin n) : ‖(z i : ℂ)‖ = r := by
  have hev := congrArg (Polynomial.eval ((z i : ℂ)⁻¹)) h
  rw [Polynomial.eval_prod, Polynomial.eval_prod] at hev
  have hl : ∏ j, Polynomial.eval ((z i : ℂ)⁻¹) (1 - C (z j : ℂ) * X) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [(z i).ne_zero])
  rw [hl, eq_comm, Finset.prod_eq_zero_iff] at hev
  obtain ⟨w, -, hw⟩ := hev
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at hw
  have hn := congrArg norm hw
  rw [norm_one, norm_mul, norm_pow, norm_inv, ha w, inv_pow] at hn
  have hz : 0 < ‖(z i : ℂ)‖ := norm_pos_iff.mpr (z i).ne_zero
  have hpow : ‖(z i : ℂ)‖ ^ f w = r ^ f w := by
    have hzf : 0 < ‖(z i : ℂ)‖ ^ f w := pow_pos hz _
    field_simp at hn
    exact hn
  exact (pow_left_inj₀ hz.le hr.le (hf w).ne').mp hpow

/-- Under the same hypotheses, `∑_i z_i⁻¹ = ∑_{f_w = 1} a_w⁻¹`. -/
theorem sum_inv_eq_of_prod_eq (z : Fin n → ℂˣ) (a : W → ℂ) (f : W → ℕ) (hf : ∀ w, 0 < f w)
    (h : ∏ i, (1 - C (z i : ℂ) * X) = ∏ w, (1 - C (a w) * X ^ f w)) {r : ℝ} (hr : 0 < r)
    (ha : ∀ w, ‖a w‖ = r ^ f w) :
    ∑ i, (z i : ℂ)⁻¹ = ∑ w ∈ Finset.univ.filter (fun w => f w = 1), (a w)⁻¹ := by
  have hinv : ∀ x : ℂ, ‖x‖ = r → x⁻¹ = starRingEnd ℂ x * ((r : ℂ) ^ 2)⁻¹ := by
    intro x hx
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hx]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ => hinv _ (norm_eq_of_prod_eq z a f hf h hr ha i),
    Finset.sum_congr rfl fun w hw => hinv _ (by
      rw [ha w, (Finset.mem_filter.mp hw).2, pow_one]),
    ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum, sum_eq_of_prod_eq z a f hf h]

/-- If all the `z_i` have absolute value `r > 0`, then
`|∑_i z_i^k| |∑_i z_i^(-k)| ≤ n²`. -/
theorem norm_sum_pow_mul_le (z : Fin n → ℂˣ) {r : ℝ} (hr : 0 < r)
    (hz : ∀ i, ‖(z i : ℂ)‖ = r) (k : ℕ) :
    ‖∑ i, (z i : ℂ) ^ k‖ * ‖∑ i, ((z i : ℂ)⁻¹) ^ k‖ ≤ (n : ℝ) ^ 2 := by
  have h1 : ‖∑ i, (z i : ℂ) ^ k‖ ≤ n * r ^ k := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz]
  have h2 : ‖∑ i, ((z i : ℂ)⁻¹) ^ k‖ ≤ n * (r⁻¹) ^ k := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, norm_inv, hz]
  calc ‖∑ i, (z i : ℂ) ^ k‖ * ‖∑ i, ((z i : ℂ)⁻¹) ^ k‖
      ≤ (n * r ^ k) * (n * (r⁻¹) ^ k) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (n : ℝ) ^ 2 := by
        rw [inv_pow]
        field_simp

/-! ### Eigenvalues -/

theorem map_inv_ofTuple (z : Fin n → ℂˣ) :
    (Eigenvalues.ofTuple z).map (fun x => x⁻¹) = Eigenvalues.ofTuple fun i => (z i)⁻¹ := by
  apply Sym.ext
  simp [Eigenvalues.ofTuple, List.map_ofFn, Function.comp_def]

/-! ### Weak inductions -/

variable {E : Type uE} {E' : Type uE'} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E']

/-- The family of the canonical uniformizers of the completions of `E'` above `v`. -/
def canonicalUniformizers (v : FinitePlace E) :
    ∀ w : FinitePlacesAbove E' v, (FiniteCompletion E' w.1)ˣ :=
  fun w => (CompletionPadic.padicField w.1).canonicalTopologicalData.uniformizerUnit

omit [NumberField E] in
theorem isUniformizerFamily_canonicalUniformizers (v : FinitePlace E) :
    IsUniformizerFamily v (canonicalUniformizers (E' := E') v) :=
  fun w => FiniteAdelicGL.completion_uniformizer_value w.1

/-- The inertia degree of a finite place of `E'` over `E` is positive. -/
theorem inertiaDeg_pos (v : FinitePlace E) (w : FinitePlacesAbove E' v) :
    0 < w.1.asIdeal.inertiaDeg (𝓞 E) :=
  Ideal.inertiaDeg_pos _ _

/-- `|χ_w(ϖ_w)| = (N v ^ (-β))^(f(w|v))` for a real `β` depending only on `χ`. -/
theorem exists_norm_finiteUniformizerValue (χ : HeckeCharacter E') :
    ∃ β : ℝ, ∀ (v : FinitePlace E) (w : FinitePlacesAbove E' v),
      ‖(χ.finiteUniformizerValue w.1 : ℂ)‖ =
        ((Ideal.absNorm v.asIdeal : ℝ) ^ (-β)) ^ w.1.asIdeal.inertiaDeg (𝓞 E) := by
  obtain ⟨β, hβ⟩ := CuspidalSatakeBound.exists_norm_finiteUniformizerValue χ
  refine ⟨β, fun v w => ?_⟩
  rw [hβ w.1, CuspidalPairEulerConvergence.residueCardinality_eq_absNorm,
    ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal, Nat.cast_pow,
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]

/-- **First power traces of a weak induction.** Outside a finite set of places `v`, the
eigenvalues of a spectral system weakly induced from `χ` satisfy
`tr(A_v) = ∑_{f(w|v) = 1} χ_w(ϖ_w)`, `tr(A_v⁻¹) = ∑_{f(w|v) = 1} χ_w(ϖ_w)⁻¹` and
`|tr(A_v^k)| |tr(A_v^(-k))| ≤ n²` for all `k`. -/
theorem exists_traces {n : ℕ} {t : SpectralSystem (FinitePlace E) n} {χ : HeckeCharacter E'}
    (ht : t.IsWeakInductionOf χ) :
    ∃ S₁ : Finset (FinitePlace E), ∀ v ∉ S₁, ∀ hv : v ∉ t.exceptional,
      t.powerTrace v hv 1 = ∑ w ∈ Finset.univ.filter
          (fun w : FinitePlacesAbove E' v => w.1.asIdeal.inertiaDeg (𝓞 E) = 1),
          (χ.finiteUniformizerValue w.1 : ℂ) ∧
      SpectralPairLog.dualPowerTrace t v hv 1 = ∑ w ∈ Finset.univ.filter
          (fun w : FinitePlacesAbove E' v => w.1.asIdeal.inertiaDeg (𝓞 E) = 1),
          (χ.finiteUniformizerValue w.1 : ℂ)⁻¹ ∧
      ∀ k : ℕ, ‖t.powerTrace v hv k‖ * ‖SpectralPairLog.dualPowerTrace t v hv k‖ ≤ (n : ℝ) ^ 2 := by
  classical
  obtain ⟨-, hev⟩ := ht
  obtain ⟨β, hβ⟩ := exists_norm_finiteUniformizerValue (E := E) χ
  refine ⟨(Filter.eventually_cofinite.mp hev).toFinset, fun v hvS hv => ?_⟩
  have hgood : ∀ hv : v ∉ t.exceptional, IsUnramifiedAbove χ v ∧
      ∀ ϖ : ∀ w : FinitePlacesAbove E' v, (FiniteCompletion E' w.1)ˣ,
        IsUniformizerFamily v ϖ → t.eulerPolynomial v hv = inducedEulerPolynomial χ v ϖ := by
    by_contra hbad
    exact hvS ((Set.Finite.mem_toFinset _).mpr hbad)
  have hpoly := (hgood hv).2 _ (isUniformizerFamily_canonicalUniformizers v)
  obtain ⟨z, hz⟩ := Eigenvalues.ofTuple_surjective n (t.eigenvalues v hv)
  have hN : 0 < (Ideal.absNorm v.asIdeal : ℝ) := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast zero_lt_one.trans this
  have hr : 0 < (Ideal.absNorm v.asIdeal : ℝ) ^ (-β) := Real.rpow_pos_of_pos hN _
  set a : FinitePlacesAbove E' v → ℂ := fun w => (χ.finiteUniformizerValue w.1 : ℂ)
  set f : FinitePlacesAbove E' v → ℕ := fun w => w.1.asIdeal.inertiaDeg (𝓞 E)
  have h : ∏ i, (1 - C (z i : ℂ) * X) = ∏ w, (1 - C (a w) * X ^ f w) := by
    have h' := hpoly
    unfold SpectralSystem.eulerPolynomial at h'
    rw [← hz, Eigenvalues.eulerPolynomial_ofTuple] at h'
    exact h'
  have hf : ∀ w, 0 < f w := inertiaDeg_pos v
  have ha : ∀ w, ‖a w‖ = ((Ideal.absNorm v.asIdeal : ℝ) ^ (-β)) ^ f w := hβ v
  have htr : ∀ k, t.powerTrace v hv k = ∑ i, (z i : ℂ) ^ k := fun k => by
    unfold SpectralSystem.powerTrace
    rw [← hz, Eigenvalues.powerTrace_ofTuple]
  have hdual : ∀ k, SpectralPairLog.dualPowerTrace t v hv k = ∑ i, ((z i : ℂ)⁻¹) ^ k := fun k => by
    unfold SpectralPairLog.dualPowerTrace
    rw [← hz, map_inv_ofTuple, Eigenvalues.powerTrace_ofTuple]
    simp
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [htr]
    simp only [pow_one]
    exact sum_eq_of_prod_eq z a f hf h
  · rw [hdual]
    simp only [pow_one]
    exact sum_inv_eq_of_prod_eq z a f hf h hr ha
  · rw [htr, hdual]
    exact norm_sum_pow_mul_le z hr (norm_eq_of_prod_eq z a f hf h hr ha) k

end Langlands.Global.WeakInductionTraces
