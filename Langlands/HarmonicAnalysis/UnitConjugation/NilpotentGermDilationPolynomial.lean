import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentGermExpansion

/-! # The constant coefficient of a nilpotent germ expansion along a dilation -/

open Filter Set
open scoped BigOperators Topology

namespace Langlands.HarmonicAnalysis.UnitConjugation

variable {A : Type*} [TopologicalSpace A]

/-- The polynomial obtained by recording each test's nilpotent orbital values with the
specified germ coefficients and dilation degrees. -/
noncomputable def nilpotentGermDilationPolynomial {n : ℕ} (L : Fin n → Distribution A)
    (degree : Fin n → ℕ) (germ : Fin n → ℂ) (f : SchwartzBruhat A) : Polynomial ℂ :=
  ∑ i, Polynomial.monomial (degree i) (germ i * L i f)

variable {F B : Type*} [NontriviallyNormedField F] [CompleteSpace F] [NormedRing B]
  [NormedAlgebra F B] [FiniteDimensional F B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- Along the iterates of a contracting square dilation, a covariant family supported on
the corresponding orbits eventually evaluates each test by a polynomial in the iterates
of the inverse modulus. If the degree-zero nilpotent distributions are multiples of
evaluation at zero, the constant term is one common multiple of the value of the test
at zero. -/
theorem exists_nilpotentGermDilationPolynomial
    (hG : NilpotentGermExpansionStatement F B)
    (t : Fˣ) (ht : ‖(t : F)‖ < 1) (x : B) (R : ℕ → Distribution B)
    (hR : ∀ k, R k ∈ invariantSupportedIn {((t : F) ^ 2) ^ k • x})
    (hscale : ∀ k f, R (k + 1) f = R k (scalarDilation (t⁻¹ ^ 2) f))
    {a : ℝ} (ha : 0 < a)
    (hhom : ∀ L ∈ nilpotentOrbitals B, ∃ d : ℕ,
      (∀ f, L (scalarDilation (t⁻¹ ^ 2) f) = ((a⁻¹ : ℝ) : ℂ) ^ d * L f) ∧
      (d = 0 → ∃ b : ℂ, ∀ f, L f = b * f 0)) :
    ∃ b : ℂ, ∀ f : SchwartzBruhat B, ∃ P : Polynomial ℂ,
      P.coeff 0 = b * f 0 ∧
      ∀ᶠ k : ℕ in atTop, R k f = P.eval (((a⁻¹ : ℝ) : ℂ) ^ k) := by
  classical
  let z (k : ℕ) : B := ((t : F) ^ 2) ^ k • x
  let χ := leftRegularCoefficients F (R := B)
  let q : ℂ := (a⁻¹ : ℝ)
  have hq : q ≠ 0 := by
    change ((a⁻¹ : ℝ) : ℂ) ≠ 0
    exact_mod_cast inv_ne_zero ha.ne'
  have hz : Tendsto z atTop (𝓝 0) := by
    have ht2 : ‖(t : F) ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ht (by decide)
    simpa [z] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht2).smul_const x
  have hχ : Tendsto (fun k => χ (z k)) atTop (𝓝 0) := by
    have hzero : χ 0 = 0 :=
      (leftRegularCoefficients_eq_zero_iff _).mpr ⟨1, by simp⟩
    rw [← hzero]
    exact (continuous_leftRegularCoefficients.continuousAt (x := (0 : B))).tendsto.comp hz
  have hmem {k : ℕ} {W : Set (Fin (Module.finrank F B) → F)} (hW : χ (z k) ∈ W) :
      R k ∈ invariantSupportedIn (χ ⁻¹' W) :=
    invariantSupportedIn_mono
      (show ({z k} : Set B) ⊆ χ ⁻¹' W from singleton_subset_iff.mpr hW) (hR k)
  obtain ⟨n, L, e, hL, he, hExp⟩ := hG
  choose d hd hd0 using fun i => hhom (L i) (hL i)
  have hzeroEval (i : Fin n) : ∃ b : ℂ, d i = 0 → ∀ f, L i f = b * f 0 := by
    by_cases hi : d i = 0
    · obtain ⟨b, hb⟩ := hd0 i hi
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose b hb using hzeroEval
  choose W hW hW0 hWexp using fun i => hExp (scalarDilation (t⁻¹ ^ 2) (e i))
  have hWnear := hχ.eventually ((isOpen_iInter_of_finite hW).mem_nhds (mem_iInter.mpr hW0))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hWnear
  have hrec (k : ℕ) (hk : N ≤ k) (i : Fin n) : R (k + 1) (e i) = q ^ d i * R k (e i) := by
    rw [hscale, hWexp i (R k) (hmem (mem_iInter.mp (hN k hk) i))]
    simp only [q, hd, he, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let c (i : Fin n) : ℂ := R N (e i) / (q ^ N) ^ d i
  have hcoeff (k : ℕ) (hk : N ≤ k) (i : Fin n) : R k (e i) = (q ^ k) ^ d i * c i := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero =>
        simp only [Nat.add_zero, c]
        field_simp [hq]
    | succ m ih =>
        rw [Nat.add_succ, hrec _ (Nat.le_add_right _ _) i, ih, pow_succ q (N + m), mul_pow]
        ring
  refine ⟨∑ i, if d i = 0 then c i * b i else 0, fun f => ?_⟩
  let P := nilpotentGermDilationPolynomial L d c f
  refine ⟨P, ?_, ?_⟩
  · simp only [P, nilpotentGermDilationPolynomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : d i = 0
    · simp [hi, hb i hi f, mul_assoc]
    · simp [hi]
  · obtain ⟨V, hV, hV0, hVexp⟩ := hExp f
    filter_upwards [hχ.eventually (hV.mem_nhds hV0), eventually_ge_atTop N] with k hkV hkN
    rw [hVexp (R k) (hmem hkV)]
    simp only [P, nilpotentGermDilationPolynomial, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoeff k hkN, show ((a⁻¹ : ℝ) : ℂ) = q from rfl]
    ring

/-- The polynomials agreeing on all sufficiently late powers of the inverse
of a positive real number below one are equal. -/
theorem germDilationPolynomial_eq_of_eventually_eval_eq
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {P Q : Polynomial ℂ}
    (h : ∀ᶠ k : ℕ in atTop,
      P.eval (((a⁻¹ : ℝ) : ℂ) ^ k) = Q.eval (((a⁻¹ : ℝ) : ℂ) ^ k)) :
    P = Q := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let f (k : ℕ) : ℂ := ((a⁻¹ : ℝ) : ℂ) ^ (N + k)
  have hpow : StrictMono (fun k : ℕ => a⁻¹ ^ k) :=
    pow_right_strictMono₀ (one_lt_inv₀ ha |>.mpr ha1)
  have hf : Function.Injective f := by
    intro k l he
    have he' : a⁻¹ ^ (N + k) = a⁻¹ ^ (N + l) := by
      dsimp [f] at he
      exact_mod_cast he
    exact Nat.add_left_cancel (hpow.injective he')
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro _ ⟨k, rfl⟩
  exact hN _ (Nat.le_add_right N k)

end Langlands.HarmonicAnalysis.UnitConjugation
