import Langlands.Analysis.Local.QuotientAverageReal
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UrysohnsLemma

/-! # Compactly supported bumps modulo a central subgroup -/

noncomputable section

open MeasureTheory Set Filter
open scoped Pointwise Topology

namespace Langlands.QuotientIntegration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- Averaging a compactly supported bump against the inverse character gives a
continuous, normalized equivariant function supported in the saturation of the
prescribed neighbourhood and compactly supported modulo the subgroup. -/
theorem exists_centralEquivariantBump
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (hZ : ∀ (z : H) g, Commute (z : G) g)
    (χ : H →ₜ* ℂˣ) (hχ : IsLocallyConstant χ) {U : Set G} (hU : IsOpen U) (hU₁ : 1 ∈ U) :
    ∃ B : C(G, ℂ), B 1 = 1 ∧ (∀ g (z : H), B (g * z.val) = (χ z : ℂ) * B g) ∧
      (∃ C : Set G, IsCompact C ∧ Function.support B ⊆ C * (H : Set G)) ∧
      Function.support B ⊆ U * (H : Set G) := by
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp (hχ.isOpen_fiber (1 : ℂˣ))
  have hV₁ : (1 : G) ∈ V := by
    change (1 : H) ∈ Subtype.val ⁻¹' V
    rw [hVeq]
    exact map_one χ
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hW₁ : (1 : G) ∈ W := ⟨hU₁, hV₁⟩
  obtain ⟨f, hf₁, hf₀, hfcomp, hfpos⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) hW.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr hW₁))
  have hf₁' : f 1 = 1 := hf₁ (mem_singleton 1)
  have hfzero (g : G) (hg : g ∉ W) : f g = 0 := hf₀ hg
  have hfχ (z : H) : ((χ z)⁻¹ : ℂˣ).val * (f z.val : ℂ) = (f z.val : ℂ) := by
    by_cases hz : z.val ∈ W
    · have hh : χ z = 1 := by
        change z ∈ {x : H | χ x = 1}
        rw [← hVeq]
        exact hz.2
      simp [hh]
    · simp [hfzero _ hz]
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let μ : Measure H := Measure.haar
  let F : G → H → ℂ := fun g z => ((χ z)⁻¹ : ℂˣ).val * (f (z.val * g) : ℂ)
  let b : G → ℂ := fun g => ∫ z : H, F g z ∂μ
  have hF : Continuous (fun p : G × H => F p.1 p.2) :=
    ((Units.continuous_val.comp χ.continuous.inv).comp continuous_snd).mul
      (Complex.continuous_ofReal.comp (f.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)))
  have hb : Continuous b := by
    rw [continuous_iff_continuousAt]
    intro g
    obtain ⟨N, hNc, hNg⟩ := exists_compact_mem_nhds g
    let C : Set H := Subtype.val ⁻¹' (tsupport f * N⁻¹)
    have hCc : IsCompact C :=
      hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hfcomp.mul hNc.inv)
    have hzero (p : G) (z : H) (hp : p ∈ N) (hz : z ∉ C) : F p z = 0 := by
      have hfp : f (z.val * p) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hfp
        apply hz
        exact ⟨z.val * p, hfp, p⁻¹, by simpa, by simp [mul_assoc]⟩
      simp [F, hfp]
    exact (continuousOn_integral_of_compact_support (μ := μ) hCc
      hF.continuousOn hzero).continuousAt hNg
  have hcov (g : G) (h : H) : b (g * h.val) = (χ h : ℂ) * b g := by
    have hfun (z : H) : F (g * h.val) z = (χ h : ℂ) * F g (h * z) := by
      have harg : z.val * (g * h.val) = (h * z).val * g := by
        rw [← mul_assoc, (hZ h (z.val * g)).eq.symm, Subgroup.coe_mul, mul_assoc]
      have hunit : χ h * (χ (h * z))⁻¹ = (χ z)⁻¹ := by
        rw [map_mul, mul_inv_rev, mul_comm (χ z)⁻¹ (χ h)⁻¹, ← mul_assoc,
          mul_inv_cancel, one_mul]
      change ((χ z)⁻¹ : ℂˣ).val * ↑(f (z.val * (g * h.val))) =
        (χ h : ℂ) * (((χ (h * z))⁻¹ : ℂˣ).val * ↑(f ((h * z).val * g)))
      rw [harg, ← mul_assoc, ← Units.val_mul, hunit]
    simp only [b, hfun, integral_const_mul, integral_mul_left_eq_self]
  have hb₁ : b 1 ≠ 0 := by
    have heq : F 1 = fun z : H => (f z.val : ℂ) := by
      funext z
      simpa [F] using hfχ z
    have hp : 0 < ∫ z : H, f z.val ∂μ := by
      have hi := integrable_subgroup_mul_of_hasCompactSupport H hH μ
        f f.continuous hfcomp 1
      apply integral_pos_of_integrable_nonneg_nonzero (f := fun z : H => f z.val)
        (x := (1 : H)) (f.continuous.comp continuous_subtype_val)
      · simpa only [mul_one] using hi
      · exact fun z => (hfpos z.val).1
      · change f 1 ≠ 0
        rw [hf₁']
        exact one_ne_zero
    change (∫ z : H, F 1 z ∂μ) ≠ 0
    rw [heq, integral_complex_ofReal (f := fun z : H => f z.val)]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  let B : C(G, ℂ) := ⟨fun g => b g / b 1, hb.div_const _⟩
  have hsupport (g : G) (hg : g ∈ Function.support B) : ∃ z : H, f (z.val * g) ≠ 0 := by
    have hb' : b g ≠ 0 := by
      intro hz
      exact hg (by simp [B, hz])
    by_contra! hz
    apply hb'
    simp [b, F, hz]
  have hrestore (g : G) (z : H) : z.val * g * (z⁻¹ : H).val = g := by
    rw [(hZ z g).eq, Subgroup.coe_inv, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨B, div_self hb₁, fun g z => ?_, ⟨tsupport f, hfcomp, ?_⟩, ?_⟩
  · change b (g * z.val) / b 1 = (χ z : ℂ) * (b g / b 1)
    rw [hcov, mul_div_assoc]
  · intro g hg
    obtain ⟨z, hz⟩ := hsupport g hg
    exact ⟨z.val * g, subset_tsupport f hz, (z⁻¹ : H).val, (z⁻¹ : H).property, hrestore g z⟩
  · intro g hg
    obtain ⟨z, hz⟩ := hsupport g hg
    have hzW : z.val * g ∈ W := by
      by_contra hh
      exact hz (hfzero _ hh)
    exact ⟨z.val * g, hzW.1, (z⁻¹ : H).val, (z⁻¹ : H).property, hrestore g z⟩

end Langlands.QuotientIntegration
