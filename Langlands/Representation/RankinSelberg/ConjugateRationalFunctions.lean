import Langlands.Representation.RankinSelberg.FunctionalEquationStatement

/-!
# Complex conjugation of the coefficients of rational zeta values

Complex conjugation of coefficients is a ring automorphism of `ℂ(X)`. It commutes with the
normalized numerators and denominators, with evaluation (`R̄(x) = conj R(x̄)`), with the
Laurent span of a set of zeta values and with normalized generators. A rational continuation
`R` of `f` gives the continuation `R̄` of `s ↦ conj f(s̄)`, and a normalized functional equation
is carried to the conjugate one.
-/

noncomputable section

namespace Langlands.RankinSelberg

open Polynomial
open scoped nonZeroDivisors ComplexConjugate

/-! ### Polynomials -/

theorem map_conj_map_conj (p : ℂ[X]) :
    (p.map (starRingEnd ℂ)).map (starRingEnd ℂ) = p := by
  ext n
  simp [Polynomial.coeff_map]

theorem eval_map_conj (p : ℂ[X]) (x : ℂ) :
    (p.map (starRingEnd ℂ)).eval x = conj (p.eval (conj x)) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id,
    Complex.conj_conj]

theorem coeff_zero_map_conj (p : ℂ[X]) :
    (p.map (starRingEnd ℂ)).coeff 0 = conj (p.coeff 0) :=
  Polynomial.coeff_map _ _

/-- Coefficientwise complex conjugation of polynomials, as a ring endomorphism. -/
def conjPolynomialHom : ℂ[X] →+* ℂ[X] :=
  Polynomial.mapRingHom (starRingEnd ℂ)

theorem conjPolynomialHom_apply (p : ℂ[X]) :
    conjPolynomialHom p = p.map (starRingEnd ℂ) :=
  rfl

theorem conjPolynomialHom_nonZeroDivisors :
    ℂ[X]⁰ ≤ ℂ[X]⁰.comap conjPolynomialHom := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, conjPolynomialHom_apply]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  exact (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr hp

/-! ### Rational functions -/

/-- Coefficientwise complex conjugation of rational functions of `X = q^(-s)`. -/
def conjRatFunc : RationalFunctions →+* RationalFunctions :=
  RatFunc.mapRingHom conjPolynomialHom conjPolynomialHom_nonZeroDivisors

theorem conjRatFunc_div (p q : ℂ[X]) :
    conjRatFunc (algebraMap ℂ[X] RationalFunctions p / algebraMap ℂ[X] RationalFunctions q) =
      algebraMap ℂ[X] RationalFunctions (p.map (starRingEnd ℂ)) /
        algebraMap ℂ[X] RationalFunctions (q.map (starRingEnd ℂ)) :=
  RatFunc.map_apply_div conjPolynomialHom conjPolynomialHom_nonZeroDivisors p q

theorem conjRatFunc_algebraMap (p : ℂ[X]) :
    conjRatFunc (algebraMap ℂ[X] RationalFunctions p) =
      algebraMap ℂ[X] RationalFunctions (p.map (starRingEnd ℂ)) := by
  simpa only [map_one, div_one, Polynomial.map_one] using conjRatFunc_div p 1

theorem conjRatFunc_X : conjRatFunc RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, conjRatFunc_algebraMap, Polynomial.map_X]

theorem conjRatFunc_conjRatFunc (f : RationalFunctions) :
    conjRatFunc (conjRatFunc f) = f := by
  rw [← RatFunc.num_div_denom f, conjRatFunc_div, conjRatFunc_div, map_conj_map_conj,
    map_conj_map_conj]

theorem conjRatFunc_injective : Function.Injective conjRatFunc := by
  intro f g h
  rw [← conjRatFunc_conjRatFunc f, h, conjRatFunc_conjRatFunc]

theorem denom_conjRatFunc_dvd (f : RationalFunctions) :
    (conjRatFunc f).denom ∣ f.denom.map (starRingEnd ℂ) := by
  have h := RatFunc.denom_div_dvd (f.num.map (starRingEnd ℂ)) (f.denom.map (starRingEnd ℂ))
  rwa [← conjRatFunc_div, RatFunc.num_div_denom] at h

theorem denom_conjRatFunc (f : RationalFunctions) :
    (conjRatFunc f).denom = f.denom.map (starRingEnd ℂ) := by
  apply Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _)
    ((RatFunc.monic_denom f).map _)
  refine associated_of_dvd_dvd (denom_conjRatFunc_dvd f) ?_
  have h := denom_conjRatFunc_dvd (conjRatFunc f)
  rw [conjRatFunc_conjRatFunc] at h
  have h' := Polynomial.map_dvd (starRingEnd ℂ) h
  rwa [map_conj_map_conj] at h'

theorem num_conjRatFunc (f : RationalFunctions) :
    (conjRatFunc f).num = f.num.map (starRingEnd ℂ) := by
  have h1 := RatFunc.num_div_denom (conjRatFunc f)
  have h2 : conjRatFunc f = algebraMap ℂ[X] RationalFunctions (f.num.map (starRingEnd ℂ)) /
      algebraMap ℂ[X] RationalFunctions (f.denom.map (starRingEnd ℂ)) := by
    rw [← conjRatFunc_div, RatFunc.num_div_denom]
  rw [denom_conjRatFunc] at h1
  have hq : algebraMap ℂ[X] RationalFunctions (f.denom.map (starRingEnd ℂ)) ≠ 0 := by
    rw [← denom_conjRatFunc]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
  exact RatFunc.algebraMap_injective ℂ ((div_left_inj' hq).mp (h1.trans h2))

theorem denom_conjRatFunc_eval (f : RationalFunctions) (x : ℂ) :
    (conjRatFunc f).denom.eval x = conj (f.denom.eval (conj x)) := by
  rw [denom_conjRatFunc, eval_map_conj]

theorem denom_conjRatFunc_eval_ne_zero_iff (f : RationalFunctions) (x : ℂ) :
    (conjRatFunc f).denom.eval x ≠ 0 ↔ f.denom.eval (conj x) ≠ 0 := by
  rw [denom_conjRatFunc_eval, ne_eq, map_eq_zero]

theorem eval_conjRatFunc (f : RationalFunctions) (x : ℂ) :
    RatFunc.eval (RingHom.id ℂ) x (conjRatFunc f) =
      conj (RatFunc.eval (RingHom.id ℂ) (conj x) f) := by
  simp only [RatFunc.eval, num_conjRatFunc, denom_conjRatFunc]
  change (f.num.map (starRingEnd ℂ)).eval x / (f.denom.map (starRingEnd ℂ)).eval x =
    conj (f.num.eval (conj x) / f.denom.eval (conj x))
  rw [eval_map_conj, eval_map_conj, map_div₀]

/-! ### The spectral variable -/

theorem conj_natCast_cpow (q : ℕ) (s : ℂ) :
    conj ((q : ℂ) ^ s) = (q : ℂ) ^ conj s := by
  have harg : (q : ℂ).arg ≠ Real.pi := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
      Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg q)]
    exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg, Complex.conj_natCast]

theorem conj_ofReal_cpow {x : ℝ} (hx : 0 ≤ x) (s : ℂ) :
    conj ((x : ℂ) ^ s) = (x : ℂ) ^ conj s := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx]
    exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

theorem conj_spectralPoint (q : ℕ) (s : ℂ) :
    conj (spectralPoint q s) = spectralPoint q (conj s) := by
  rw [spectralPoint, spectralPoint, conj_natCast_cpow, map_neg]

/-! ### Continuations and functional equations -/

/-- A rational continuation `R` of `f` gives the continuation `R̄` of `s ↦ conj f(s̄)`. -/
theorem HasRationalContinuation.conj {q : ℕ} {f : ℂ → ℂ} {R : RationalFunctions}
    (h : HasRationalContinuation q f R) :
    HasRationalContinuation q (fun s => conj (f (conj s))) (conjRatFunc R) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun s hs => ?_⟩
  have hs' : a < (conj s).re := by simpa only [Complex.conj_re] using hs
  obtain ⟨h1, h2⟩ := ha (conj s) hs'
  refine ⟨?_, ?_⟩
  · rw [denom_conjRatFunc_eval_ne_zero_iff, conj_spectralPoint]
    exact h1
  · rw [eval_conjRatFunc, conj_spectralPoint]
    exact congrArg (starRingEnd ℂ) h2

/-- Coefficientwise conjugation of a unit of `ℂ`. -/
def conjUnit (c : ℂˣ) : ℂˣ :=
  Units.map (starRingEnd ℂ : ℂ →* ℂ) c

@[simp] theorem conjUnit_val (c : ℂˣ) : ((conjUnit c : ℂˣ) : ℂ) = conj (c : ℂ) :=
  rfl

theorem conjUnit_conjUnit (c : ℂˣ) : conjUnit (conjUnit c) = c := by
  ext
  simp

theorem conj_epsilonMonomial (q : ℕ) (c : ℂˣ) (m : ℤ) (s : ℂ) :
    conj (epsilonMonomial q c m s) = epsilonMonomial q (conjUnit c) m (conj s) := by
  rw [epsilonMonomial, epsilonMonomial, map_mul, map_zpow₀, conj_spectralPoint, conjUnit_val]

/-- The conjugate of a normalized functional equation. -/
theorem NormalizedFunctionalEquation.conj {q : ℕ} {P Pdual : ℂ[X]} {ζ c : ℂˣ} {e : ℕ}
    {m : ℤ} {R Rdual : RationalFunctions}
    (h : NormalizedFunctionalEquation q P Pdual ζ c e m R Rdual) :
    NormalizedFunctionalEquation q (P.map (starRingEnd ℂ)) (Pdual.map (starRingEnd ℂ))
      (conjUnit ζ) (conjUnit c) e m (conjRatFunc R) (conjRatFunc Rdual) := by
  intro s h1 h2
  rw [denom_conjRatFunc_eval_ne_zero_iff, conj_spectralPoint] at h1 h2
  have h2' : Rdual.denom.eval (spectralPoint q (1 - conj s)) ≠ 0 := by
    simpa only [map_sub, map_one] using h2
  have hfe := congrArg (starRingEnd ℂ) (h (conj s) h1 h2')
  simp only [map_mul, map_pow, conj_epsilonMonomial, Complex.conj_conj] at hfe
  rw [eval_map_conj, eval_map_conj, eval_conjRatFunc, eval_conjRatFunc, conj_spectralPoint,
    conj_spectralPoint, conjUnit_val]
  simpa only [map_sub, map_one, conj_spectralPoint, Complex.conj_conj] using hfe

/-! ### Laurent spans and normalized generators -/

theorem exists_laurent_conjRatFunc (a : LaurentCoefficients) :
    ∃ b : LaurentCoefficients, laurentToRatFunc b = conjRatFunc (laurentToRatFunc a) := by
  induction a using LaurentPolynomial.induction_on_mul_T with
  | mul_T p n =>
    refine ⟨(p.map (starRingEnd ℂ)).toLaurent * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
    rw [map_mul, map_mul, laurentToRatFunc_toLaurent, laurentToRatFunc_toLaurent,
      laurentToRatFunc_T, map_mul, map_zpow₀, conjRatFunc_X, conjRatFunc_algebraMap]

theorem conjRatFunc_mem_zetaSpan {S : Set RationalFunctions} {f : RationalFunctions}
    (hf : f ∈ zetaSpan S) : conjRatFunc f ∈ zetaSpan (conjRatFunc '' S) := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact mem_zetaSpan ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := exists_laurent_conjRatFunc a
    rw [Algebra.smul_def, map_mul, algebraMap_laurent, ← hb, ← algebraMap_laurent,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ b hx

/-- Normalized generators of a set of zeta values are carried to normalized generators of its
image under coefficientwise conjugation. -/
theorem IsNormalizedGenerator.conj {S S' : Set RationalFunctions} {P : ℂ[X]}
    (hS : S' = conjRatFunc '' S) (h : IsNormalizedGenerator S P) :
    IsNormalizedGenerator S' (P.map (starRingEnd ℂ)) := by
  subst hS
  rw [isNormalizedGenerator_iff] at h ⊢
  obtain ⟨h0, hclear, hmem⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_zero_map_conj, h0, map_one]
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, ha⟩ := hclear f hf
    obtain ⟨b, hb⟩ := exists_laurent_conjRatFunc a
    exact ⟨b, by rw [hb, ha, map_mul, conjRatFunc_algebraMap]⟩
  · have := conjRatFunc_mem_zetaSpan hmem
    rwa [map_inv₀, conjRatFunc_algebraMap] at this

end Langlands.RankinSelberg
