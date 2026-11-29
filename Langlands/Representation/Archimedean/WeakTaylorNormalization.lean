import Langlands.Representation.Archimedean.WeakTaylorComposition
import Mathlib.Analysis.Analytic.Order

/-! # Division by a parameter power in a weak Taylor family -/

noncomputable section

open Filter Langlands.Archimedean.RealBlockMultiplierAnalytic
open scoped Topology

set_option autoImplicit false

namespace Langlands.Archimedean.WeakTaylorAffineIntertwiner

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem normalizedDeriv_pow_mul (q d : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    iteratedDeriv (q + d) (fun z => z ^ q * g z) 0 / ((q + d).factorial : ℂ) =
      iteratedDeriv d g 0 / (d.factorial : ℂ) := by
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ q) 0 := by fun_prop
  rw [normalizedDeriv_mul (q + d) hpow hg]
  rw [Finset.sum_eq_single q]
  · have hq : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
    simp only [iteratedDeriv_fun_pow_zero, ↓reduceIte, div_self hq, one_mul, Nat.add_sub_cancel_left]
  · intro a _ ha
    simp only [iteratedDeriv_fun_pow_zero, ite_eq_right ha, Nat.cast_zero, zero_div, zero_mul]
  · exact fun h => False.elim (h (Finset.mem_range.mpr (by omega)))

/-- Divide by a parameter power off zero and assign the proposed leading map at zero. -/
def divideParameterPower (T : ℂ → V →ₗ[ℂ] W) (A : V →ₗ[ℂ] W) (q : ℕ) (z : ℂ) : V →ₗ[ℂ] W :=
  if z = 0 then A else (z ^ q)⁻¹ • T z

/-- If all Taylor maps below degree `q` vanish, the divided family is weakly
analytic and its normalized maps are the original Taylor maps shifted by `q`. -/
def WeakTaylorNormalizationStatement : Prop :=
  ∀ (T : ℂ → V →ₗ[ℂ] W) (A : ℕ → V →ₗ[ℂ] W) (q : ℕ),
    (∀ v, IsWeaklyAnalyticAt (fun z => T z v) 0) → HasWeakTaylorCoefficients T A →
    (∀ d < q, A d = 0) →
    (∀ v, IsWeaklyAnalyticAt (fun z => divideParameterPower T (A q) q z v) 0) ∧
      HasWeakTaylorCoefficients (divideParameterPower T (A q) q) (fun d => A (q + d))

theorem weakTaylorNormalization : WeakTaylorNormalizationStatement (V := V) (W := W) := by
  intro T A q hT hA hlow
  have hboth (v : V) (ℓ : Module.Dual ℂ W) :
      AnalyticAt ℂ (fun z => ℓ (divideParameterPower T (A q) q z v)) 0 ∧
      ∀ d, ℓ (A (q + d) v) =
        iteratedDeriv d (fun z => ℓ (divideParameterPower T (A q) q z v)) 0 / (d.factorial : ℂ) := by
    let f := fun z => ℓ (T z v)
    have hf : AnalyticAt ℂ f 0 := hT v ℓ
    have hzero : ∀ i < q, iteratedDeriv i f 0 = 0 := by
      intro i hi
      have h := hA i v ℓ
      rw [hlow i hi, LinearMap.zero_apply, map_zero] at h
      change 0 = iteratedDeriv i f 0 / (i.factorial : ℂ) at h
      exact (div_eq_zero_iff.mp h.symm).resolve_right (by exact_mod_cast Nat.factorial_ne_zero i)
    obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt hf).mp
      ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr hzero)
    have heq : f =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ q * g z := by
      change ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ q * g z
      simpa only [sub_zero, smul_eq_mul] using he
    have hcoef (d : ℕ) : ℓ (A (q + d) v) = iteratedDeriv d g 0 / (d.factorial : ℂ) := by
      rw [hA (q + d) v ℓ]
      change iteratedDeriv (q + d) f 0 / ((q + d).factorial : ℂ) = _
      rw [heq.iteratedDeriv_eq (q + d), normalizedDeriv_pow_mul q d hg]
    have hdiv : (fun z => ℓ (divideParameterPower T (A q) q z v)) =ᶠ[𝓝 (0 : ℂ)] g := by
      filter_upwards [heq] with z hz
      by_cases hz₀ : z = 0
      · subst z
        simpa only [divideParameterPower, ite_eq_left (rfl : (0 : ℂ) = 0), ↓reduceIte, Nat.add_zero, iteratedDeriv_zero,
          Nat.factorial_zero, Nat.cast_one, div_one] using hcoef 0
      · rw [divideParameterPower, ite_eq_right hz₀, LinearMap.smul_apply, map_smul, smul_eq_mul]
        change (z ^ q)⁻¹ * f z = g z
        rw [hz, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero q hz₀), one_mul]
    exact ⟨hg.congr hdiv.symm, fun d => by rw [hdiv.iteratedDeriv_eq d]; exact hcoef d⟩
  exact ⟨fun v ℓ => (hboth v ℓ).1, fun d v ℓ => (hboth v ℓ).2 d⟩

end Langlands.Archimedean.WeakTaylorAffineIntertwiner
