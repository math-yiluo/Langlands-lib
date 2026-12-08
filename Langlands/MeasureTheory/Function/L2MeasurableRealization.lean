import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Linear measurable representatives and comparison of square integrals -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped ENNReal

namespace Langlands

variable {X : Type*} [MeasurableSpace X]

/-- Every complex `L²` class admits a measurable representative, and these
representatives can be chosen linearly. -/
theorem exists_measurableLp_section (m : Measure X) :
    ∃ s : Lp ℂ 2 m →ₗ[ℂ] (X → ℂ), ∀ v, Measurable (s v) ∧ (s v) =ᵐ[m] v := by
  let V : Submodule ℂ (X → ℂ) := {
    carrier := {f | Measurable f ∧ MemLp f 2 m}
    zero_mem' := ⟨measurable_const, MemLp.zero⟩
    add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
    smul_mem' := fun z f hf => ⟨hf.1.const_smul z, hf.2.const_smul z⟩ }
  let q : V →ₗ[ℂ] Lp ℂ 2 m := {
    toFun := fun f => f.property.2.toLp f.val
    map_add' := fun f g => MemLp.toLp_add f.property.2 g.property.2
    map_smul' := fun z f => MemLp.toLp_const_smul z f.property.2 }
  have hq : Function.Surjective q := by
    intro v
    let f := (Lp.aestronglyMeasurable v).mk v
    have hfv : (v : X → ℂ) =ᵐ[m] f := (Lp.aestronglyMeasurable v).ae_eq_mk
    have hf : MemLp f 2 m := MemLp.ae_eq hfv (Lp.memLp v)
    refine ⟨⟨f, (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable, hf⟩, ?_⟩
    apply Lp.ext
    exact hf.coeFn_toLp.trans hfv.symm
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  refine ⟨V.subtype.comp s, fun v => ⟨(s v).property.1, ?_⟩⟩
  have he : q (s v) = v := DFunLike.congr_fun hs v
  have hae : (s v).val =ᵐ[m] (q (s v) : X → ℂ) := (s v).property.2.coeFn_toLp.symm
  rwa [he] at hae

/-- A bound between two measures gives the corresponding square-root bound
between the `L²` norms of a representative. -/
theorem squareIntegral_le_of_measure_le_smul {ν₀ ν : Measure X} {C : ℝ} (hC : 0 ≤ C)
    (hdom : ν ≤ ENNReal.ofReal C • ν₀) {v : Lp ℂ 2 ν₀} {f : X → ℂ}
    (hf : f =ᵐ[ν₀] v) :
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂ν) < ∞ ∧
      Real.sqrt (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂ν).toReal ≤ Real.sqrt C * ‖v‖ := by
  let I := ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂ν
  change I < ∞ ∧ Real.sqrt I.toReal ≤ _
  have hv₀ : MemLp (v : X → ℂ) 2 ν₀ := Lp.memLp v
  have hv : MemLp f 2 ν₀ := MemLp.ae_eq hf.symm hv₀
  have hv' : MemLp f 2 ν := hv.of_measure_le_smul ENNReal.ofReal_ne_top hdom
  have hfin : I < ∞ := by
    have hi := hv'.integrable_enorm_pow (p := 2) (by decide)
    simpa [I] using hasFiniteIntegral_iff_enorm.mp hi.hasFiniteIntegral
  have hn : eLpNorm f 2 ν = I ^ (1 / 2 : ℝ) := by
    simpa only [I, ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by norm_num)
        hv'.aestronglyMeasurable
  have hcmp := eLpNorm_le_of_measure_le_smul hdom (f := f) (p := (2 : ℝ≥0∞))
  change eLpNorm f 2 ν ≤ _ at hcmp
  rw [hn, eLpNorm_congr_ae hf] at hcmp
  have htop : ENNReal.ofReal C ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm v 2 ν₀ ≠ ∞ :=
    ENNReal.mul_ne_top (by finiteness) hv₀.eLpNorm_ne_top
  have hr := ENNReal.toReal_mono htop hcmp
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hC, ← Lp.norm_def] at hr
  have hexp : (1 / (2 : ℝ≥0∞)).toReal = 1 / (2 : ℝ) := by norm_num
  exact ⟨hfin, by simpa only [hexp, ← Real.sqrt_eq_rpow] using hr⟩

end Langlands
