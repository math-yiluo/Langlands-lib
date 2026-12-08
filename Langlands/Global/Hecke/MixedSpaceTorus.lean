import Langlands.Global.Hecke.MixedSpaceUnfolding

/-!
# Invariance of fundamental-cone integrals under the norm-one torus

Let `V = mixedSpace K` be the mixed space of a number field `K`, with norm
`N = mixedEmbedding.norm`, and `C = fundamentalCone K`. The units `(𝓞 K)ˣ` act on `V` by
multiplication, and the translates `u • C` cover almost every point of `V` exactly
`torsionOrder K` times. Consequently, for a function `h` invariant under the units, the integral
`∫_C h` does not depend on the choice of fundamental domain, and so it is unchanged when `h` is
replaced by `x ↦ h (t * x)` for any `t` of norm one (`setIntegral_fundamentalCone_comp_mul`).
If moreover `h (t * x) = c * h x` with `c ≠ 1`, then `∫_C h = 0`
(`setIntegral_fundamentalCone_eq_zero_of_comp_mul`).
-/

open MeasureTheory Set Filter
open scoped Topology Classical

noncomputable section

namespace Langlands.Global.Hecke

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

local notation "V" => mixedSpace K

/-- Multiplication by a point of norm one preserves Lebesgue measure on the mixed space. -/
lemma measurePreserving_mul_of_norm_eq_one {t : V} (ht : mixedEmbedding.norm t = 1) :
    MeasurePreserving (fun x : V => t * x) volume volume := by
  refine ⟨(continuous_const.mul continuous_id).measurable, ?_⟩
  have := map_mulL_volume (y := t) (by rw [ht]; exact one_ne_zero)
  rw [ht, inv_one, ENNReal.ofReal_one, one_smul] at this
  exact this

lemma measurableEmbedding_mul {t : V} (ht : mixedEmbedding.norm t ≠ 0) :
    MeasurableEmbedding (fun x : V => t * x) :=
  (mulHomeomorph ht).measurableEmbedding

omit [NumberField K] in
lemma unit_smul_mul_comm (u : (𝓞 K)ˣ) (t x : V) : u • (t * x) = t * (u • x) := by
  rw [unit_smul_eq_mul, unit_smul_eq_mul, mul_left_comm]

/-- **Torus invariance.** For `h` invariant under the units and `t` of norm one,
`∫_C h (t * x) = ∫_C h x` over the fundamental cone `C`. -/
theorem setIntegral_fundamentalCone_comp_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t : V} (ht : mixedEmbedding.norm t = 1) {h : V → E}
    (hu : ∀ (u : (𝓞 K)ˣ) (x : V), h (u • x) = h x)
    (h1 : IntegrableOn h (fundamentalCone K))
    (h2 : IntegrableOn (fun x => h (t * x)) (fundamentalCone K)) :
    ∫ x in fundamentalCone K, h (t * x) = ∫ x in fundamentalCone K, h x := by
  set C := fundamentalCone K with hC_def
  have hC : MeasurableSet C := measurableSet_fundamentalCone K
  have ht0 : mixedEmbedding.norm t ≠ 0 := by rw [ht]; exact one_ne_zero
  set s : V := t⁻¹ with hs_def
  have hst : s * t = 1 := by rw [mul_comm]; exact mul_inv_cancel_of_norm_ne_zero ht0
  have mp_t := measurePreserving_mul_of_norm_eq_one ht
  have me_t := measurableEmbedding_mul ht0
  -- the first series, with sum `w • ∫_C h (t * ·)`
  set Ψ : V → E := fun y => C.indicator (1 : V → ℝ) (s * y) • h y with hΨ_def
  have hΨt : (fun z => Ψ (t * z)) = C.indicator (fun z => h (t * z)) := by
    funext z
    simp only [hΨ_def, ← mul_assoc, hst, one_mul]
    by_cases hz : z ∈ C <;> simp [hz]
  have hΨi : Integrable Ψ := by
    rw [← mp_t.integrable_comp_emb me_t]
    change Integrable (fun z => Ψ (t * z))
    rw [hΨt, integrable_indicator_iff hC]
    exact h2
  have hΨint : ∫ y, Ψ y = ∫ z in C, h (t * z) := by
    rw [← mp_t.integral_comp me_t]
    change ∫ z, Ψ (t * z) = _
    rw [hΨt, integral_indicator hC]
  have hA := hasSum_setIntegral_unit_smul hΨi
  rw [hΨint] at hA
  -- the second series, with sum `w • ∫_C h`
  set Θ : V → E := fun y => C.indicator h (t * y) with hΘ_def
  have hΘi : Integrable Θ :=
    (mp_t.integrable_comp_emb me_t).mpr ((integrable_indicator_iff hC).mpr h1)
  have hΘint : ∫ y, Θ y = ∫ z in C, h z := by
    rw [← integral_indicator hC]
    exact mp_t.integral_comp me_t (C.indicator h)
  have hB := hasSum_setIntegral_unit_smul hΘi
  rw [hΘint] at hB
  have hB' := (Equiv.inv (𝓞 K)ˣ).hasSum_iff.mpr hB
  -- the terms agree
  have hterm : ∀ u : (𝓞 K)ˣ, ∫ x in C, Ψ (u • x) = ∫ x in C, Θ (u⁻¹ • x) := by
    intro u
    set F : V → E := C.indicator (fun x => Ψ (u • x)) with hF_def
    have mp := mp_t.comp (measurePreserving_unit_smul u⁻¹)
    have me := me_t.comp (measurableEmbedding_unit_smul u⁻¹)
    rw [← integral_indicator hC, ← integral_indicator hC, ← mp.integral_comp me F]
    congr 1
    funext x
    have hx' : s * (u • (t * (u⁻¹ • x))) = x := by
      rw [unit_smul_mul_comm, smul_inv_smul, ← mul_assoc, hst, one_mul]
    simp only [Function.comp_apply]
    rw [hF_def]
    by_cases hy : t * (u⁻¹ • x) ∈ C
    · rw [indicator_of_mem hy]
      simp only [hΨ_def]
      rw [hx', hu]
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_smul]
        simp only [hΘ_def]
        rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_smul]
    · rw [indicator_of_notMem hy]
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx]
        simp only [hΘ_def]
        rw [indicator_of_notMem hy]
      · rw [indicator_of_notMem hx]
  have hAB : HasSum (fun u : (𝓞 K)ˣ => ∫ x in C, Ψ (u • x))
      ((Units.torsionOrder K : ℝ) • ∫ x in C, h x) := by
    convert hB' using 1
    funext u
    exact hterm u
  have hw : (Units.torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Units.torsionOrder_ne_zero K)
  exact smul_right_injective E hw (hA.unique hAB)

/-- If `h` is invariant under the units and `h (t * x) = c * h x` for some `t` of norm one and
`c ≠ 1`, then `∫_C h = 0`. -/
theorem setIntegral_fundamentalCone_eq_zero_of_comp_mul {t : V}
    (ht : mixedEmbedding.norm t = 1) {h : V → ℂ} (hu : ∀ (u : (𝓞 K)ˣ) (x : V), h (u • x) = h x)
    (h1 : IntegrableOn h (fundamentalCone K)) {c : ℂ} (hc : ∀ x, h (t * x) = c * h x)
    (hc1 : c ≠ 1) : ∫ x in fundamentalCone K, h x = 0 := by
  have h2 : IntegrableOn (fun x => h (t * x)) (fundamentalCone K) := by
    simp_rw [hc]
    exact h1.const_mul c
  have key := setIntegral_fundamentalCone_comp_mul ht hu h1 h2
  simp_rw [hc] at key
  rw [integral_const_mul] at key
  have : (c - 1) * ∫ x in fundamentalCone K, h x = 0 := by rw [sub_mul, key, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc1)

end Langlands.Global.Hecke

end
