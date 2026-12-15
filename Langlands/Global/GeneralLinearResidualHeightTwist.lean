import Langlands.Global.GeneralLinearResidualHeightExponents
import Langlands.Global.GeneralLinearResidualHeightSteps
import Langlands.Global.Factors.CuspidalNormPowerTwist

/-! # Recovering the spectrum from the translation equations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
open Langlands.Unramified Filter

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype B] {n : ℕ}
  {u : B → ℂˣ} {A : Eigenvalues n} {Y : B → E} {f : E → ℂ}
  {F : Type} [Field F] [NumberField F]

/-- The algebraic span of all translates of a scalar height function. -/
def heightTranslateSpan (f : E → ℂ) : Submodule ℂ (E → ℂ) :=
  Submodule.span ℂ (Set.range fun y : E => fun x => f (x - y))

omit [NormedSpace ℝ E] in
theorem sub_translate_mem_heightTranslateSpan {g : E → ℂ} (hg : g ∈ heightTranslateSpan f)
    (c : ℂ) (y : E) : (fun x => g x - c * g (x - y)) ∈ heightTranslateSpan f := by
  refine (heightTranslateSpan f).sub_mem hg ((heightTranslateSpan f).smul_mem c ?_)
  change (fun x => g (x - y)) ∈ heightTranslateSpan f
  induction hg using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨z, rfl⟩ := hk
    exact Submodule.subset_span ⟨y + z, by ext; simp [sub_sub]⟩
  | zero => exact (heightTranslateSpan f).zero_mem
  | add _ _ _ _ h₁ h₂ => exact (heightTranslateSpan f).add_mem h₁ h₂
  | smul a _ _ h => exact (heightTranslateSpan f).smul_mem a h

private theorem elementary_univ_map {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (b : ι → ℂˣ) (A : Eigenvalues n) (h : (A : Multiset ℂˣ) = Finset.univ.val.map b) (i : ℕ) :
    elementaryCoefficient A i =
      ∑ s ∈ Finset.univ.powerset.filter (fun s : Finset ι => s.card = i), ∏ j ∈ s, (b j : ℂ) := by
  have he : Eigenvalues.eulerPolynomial A =
      ∏ j, (Polynomial.C (-(b j : ℂ)) * Polynomial.X + 1) := by
    simp [Eigenvalues.eulerPolynomial, h, Multiset.map_map, sub_eq_neg_add]
  rw [elementaryCoefficient, he, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
    ← map_prod, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter, Finset.mul_sum]
  simp only [eq_comm (a := i)]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_neg, (Finset.mem_filter.mp hs).2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

omit [NormedSpace ℝ E] in
theorem IsHeightHeckeSolution.spectrum_eq (hf : IsHeightHeckeSolution u A Y f)
    (hn : Fintype.card B = n) (hne : f ≠ 0) (c : B → ℂˣ)
    (he : ∀ j x, f (x + Y j) = (c j : ℂ) * f x) :
    (A : Multiset ℂˣ) = Finset.univ.val.map (fun j => u j * c j) := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change f x ≠ 0 at hx
  have hsum (s : Finset B) (w : E) : f (w + ∑ j ∈ s, Y j) = (∏ j ∈ s, (c j : ℂ)) * f w := by
    induction s using Finset.induction_on generalizing w with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, ← add_assoc, ih, he]
      ring
  let D : Eigenvalues n := ⟨Finset.univ.val.map (fun j => u j * c j), by simp [hn]⟩
  have heq : A = D := by
    apply Eigenvalues.eulerPolynomial_injective
    ext i
    by_cases hi : i < n + 1
    · have hcoeff : elementaryCoefficient A i = elementaryCoefficient D i := by
        apply mul_right_cancel₀ hx
        rw [← hf ⟨i, hi⟩ x, elementary_univ_map (fun j => u j * c j) D rfl, Finset.sum_mul]
        simp only [hsum, Units.val_mul, Finset.prod_mul_distrib, mul_assoc]
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hcoeff
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Eigenvalues.eulerPolynomial_natDegree]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Eigenvalues.eulerPolynomial_natDegree]; omega)]
  exact congrArg Subtype.val heq

theorem normPower_heightLogStep (v : FinitePlace F) (z : ℂ) :
    ((HeckeCharacter.normPower F (-z)).finiteUniformizerValue v : ℂ) =
      Complex.exp (z * heightLogStep v) := by
  have hq : (CuspidalPairFunctionalEquation.residueCardinality v : ℂ) ≠ 0 := by
    have := CuspidalPairEulerConvergence.two_le_residueCardinality v
    exact_mod_cast (show CuspidalPairFunctionalEquation.residueCardinality v ≠ 0 by omega)
  rw [NormPowerTwist.finiteUniformizerValue_normPower, Complex.cpow_def_of_ne_zero hq,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), neg_neg, mul_comm,
    CuspidalPairEulerConvergence.residueCardinality_eq_absNorm, heightLogStep_eq]

/-- A single set of exponents matches every spectrum in the given family of equations.
The exponential solution is in the algebraic span of translates of the original one. -/
theorem exists_height_normPower_twist (hn : Fintype.card B = n) (hc : Continuous f) (hne : f ≠ 0)
    (hgood : ∀ᶠ v : FinitePlace F in cofinite, ∃ (u : B → ℂˣ) (A : Eigenvalues n),
      IsHeightHeckeSolution u A (fun j => heightLogStep v • Y j) f) :
    ∃ (g : E → ℂ) (s : B → ℂ), g ∈ heightTranslateSpan f ∧ Continuous g ∧ g ≠ 0 ∧
      (∀ i j, Y i = Y j → s i = s j) ∧
      (∀ j (t : ℝ) x, g (x + t • Y j) = Complex.exp (-(s j) * t) * g x) ∧
      ∀ (v : FinitePlace F) (u : B → ℂˣ) (A : Eigenvalues n),
        IsHeightHeckeSolution u A (fun j => heightLogStep v • Y j) f →
        (A : Multiset ℂˣ) = Finset.univ.val.map
          (fun j => u j * (HeckeCharacter.normPower F (s j)).finiteUniformizerValue v) := by
  let P := fun g : E → ℂ => g ∈ heightTranslateSpan f ∧ Continuous g ∧
    ∀ (v : FinitePlace F) (u : B → ℂˣ) (A : Eigenvalues n),
      IsHeightHeckeSolution u A (fun j => heightLogStep v • Y j) f →
      IsHeightHeckeSolution u A (fun j => heightLogStep v • Y j) g
  have hP (g) (hg : P g) (c : ℂ) (y : E) : P (fun x => g x - c * g (x - y)) := by
    have hgc := hg.2.1
    exact ⟨sub_translate_mem_heightTranslateSpan hg.1 c y, by fun_prop,
      fun v u A he => (hg.2.2 v u A he).sub_translate c y⟩
  have hf : P f := ⟨Submodule.subset_span ⟨0, by ext; simp⟩, hc, fun _ _ _ h => h⟩
  obtain ⟨v, w, ⟨u, A, ha⟩, ⟨u', A', hb⟩, hirr⟩ := exists_irrational_heightLogSteps hgood
  obtain ⟨g, hg, hgn, htrans⟩ := exists_simultaneous_height_exponents (Y := Y) hn hP
    (fun _ h => h.2.1) hf hne hirr (fun _ h => h.2.2 v u A ha) (fun _ h => h.2.2 w u' A' hb)
  have hex (y : E) : ∃ z : ℂ, ∀ j, Y j = y → ∀ (t : ℝ) x,
      g (x + t • Y j) = Complex.exp (z * t) * g x := by
    by_cases h : y ∈ Set.range Y
    · obtain ⟨i, rfl⟩ := h
      obtain ⟨z, hz⟩ := htrans i
      exact ⟨z, fun j hj => by rw [hj]; exact hz⟩
    exact ⟨0, fun j hj => (h ⟨j, hj⟩).elim⟩
  choose z hz using hex
  refine ⟨g, fun j => -z (Y j), hg.1, hg.2.1, hgn, fun i j h => congrArg (fun y => -z y) h,
    fun j => by simpa only [neg_neg] using hz _ j rfl, ?_⟩
  intro p b C he
  refine (hg.2.2 p b C he).spectrum_eq hn hgn _ (fun j x => ?_)
  rw [normPower_heightLogStep]
  exact hz _ j rfl _ x

end Langlands.Global.GeneralLinearResidual
