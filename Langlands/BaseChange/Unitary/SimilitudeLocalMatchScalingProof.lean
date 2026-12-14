import Langlands.BaseChange.Unitary.SimilitudeLocalMatchScaling

/-! Rescaling in the quotient formula and in both measure transport laws. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem change_orbital_measures {X : Type} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
    {θ : X →* X} {mu : Measure X} (m : SimilitudeLocalOrbitalMeasures θ mu)
    (f : X → ℂ) (c : ℝ≥0) (hc : 0 < c) :
    ∃ n : SimilitudeLocalOrbitalMeasures θ mu, ∀ x,
      n.centralizer x = c • m.centralizer x ∧ n.quotient x = c⁻¹ • m.quotient x ∧
      n.value f x = c⁻¹ • m.value f x := by
  have hr (x : X) := m.centralizerRightInvariant x
  have hh (x : X) : (c • m.centralizer x).IsHaarMeasure := by
    have := m.centralizerHaar x
    exact Measure.IsHaarMeasure.smul _ (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top
  have hi (x : X) : (c • m.centralizer x).IsMulRightInvariant := by infer_instance
  have hq (x : X) : IsCompatible (twistedCentralizer θ x) mu (c • m.centralizer x)
      (c⁻¹ • m.quotient x) := by
    have h := m.compatible x
    have hQ (g : X → ℂ) : quotientAverage (twistedCentralizer θ x) (c • m.centralizer x) g =
        fun q => (c : ℝ) • quotientAverage (twistedCentralizer θ x) (m.centralizer x) g q := by
      funext q
      induction q using Quotient.inductionOn with
      | h a => exact integral_smul_nnreal_measure _ c
    refine ⟨?_, ?_, fun a => (h.right_invariant a).smul_measure _, ?_, ?_⟩
    · intro he
      apply h.nonzero
      rw [← smul_inv_smul₀ hc.ne' (m.quotient x), he, smul_zero]
    · have := h.regular
      exact Measure.Regular.smul ENNReal.coe_ne_top
    · intro g hg hk
      rw [hQ]
      exact ((h.averaging_integrable g hg hk).smul (c : ℝ)).smul_measure_nnreal
    · intro g hg hk
      rw [hQ, integral_smul_nnreal_measure, integral_smul, h.integral_formula g hg hk]
      exact inv_smul_smul₀ hc.ne' _
  exact ⟨⟨m.haar, m.rightInvariant, fun x => c • m.centralizer x, hh, hi,
    fun x => c⁻¹ • m.quotient x, hq⟩, fun x => ⟨rfl, rfl, integral_smul_nnreal_measure _ _⟩⟩

/-- The same normalization works in both transport laws and every fibre. -/
theorem similitudeLocalMatchScaling : SimilitudeLocalMatchScaling := by
  intro k _ _ G H _ _ i j τ l v mu mu' m m' s f φ r hm c hc
  obtain ⟨n, hn⟩ := change_orbital_measures m f c hc
  obtain ⟨n', hn'⟩ := change_orbital_measures m' φ c hc
  refine ⟨n, n', ?_, hn, hn'⟩
  intro g hg
  obtain ⟨ho, ht, a, b, he, hs⟩ := hm g hg
  refine ⟨?_, ?_, a, b, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, y, h1, h2, h3⟩ := ho x hx
    refine ⟨e, y, h1, h2, ?_⟩
    rw [(hn g).1, (hn x).1, Measure.map_smul (f := e) c e.continuous.measurable.aemeasurable, h3]
  · intro u hu
    obtain ⟨e, y, h1, h2, h3⟩ := ht u hu
    refine ⟨e, y, h1, h2, ?_⟩
    rw [(hn g).1, (hn' u).1, Measure.map_smul (f := e) c e.continuous.measurable.aemeasurable, h3]
  · intro h
    simp_rw [fun x => (hn x).2.2, fun u => (hn' u).2.2, ← Finset.smul_sum, he h]
  · intro h
    constructor
    · intro x hx
      rw [(hn x).2.2, (hn g).2.2, (hs h).1 x hx]
    · intro x y hx hy
      rw [(hn' x).2.2, (hn' y).2.2, (hs h).2 x y hx hy]

end Langlands.BaseChange.Unitary
