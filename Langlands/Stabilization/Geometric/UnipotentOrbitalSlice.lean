import Langlands.Stabilization.Geometric.UnipotentLeviMeasure
import Mathlib.MeasureTheory.Measure.Support

/-! # Projecting the part of an orbital measure over an open set -/

noncomputable section
open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration Topology Set Filter
open scoped ENNReal NNReal Classical
set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.OrbitalLift.QuotientMeasure

variable {L M : Type u} [Group L] [TopologicalSpace L] [MeasurableSpace L]
    [MeasurableSpace M]
    {x : L} (m : QuotientMeasure x) (U : Set L) (p : L → M)

/-- Push the restriction to the open set at the added places to the old variables. -/
def slice : Measure M := (m.image.restrict U).map p

variable [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L]
    [SecondCountableTopology L] [BorelSpace L] (hc : ConjugacyMeasureStatement.{u})

include hc m in
theorem image_nonzero : m.image ≠ 0 := by
  simpa [onLevi] using m.onLevi_nonzero (MonoidHom.id L) hc measurable_id

include hc m in
theorem image_orbit : ∀ᵐ a ∂m.image, IsConj x a := by
  simpa [onLevi] using m.onLevi_orbit (MonoidHom.id L) hc MeasurableEmbedding.id

include hc m in
theorem image_invariant : ConjugacyInvariant m.image := by
  simpa [onLevi] using m.onLevi_invariant (MonoidHom.id L) hc measurable_id
    (fun g => ⟨g,fun _ => rfl⟩)

include hc m in
theorem image_eval (f : L → ℂ) : (∫ a, f a ∂m.image) = m.eval f := by
  simpa [onLevi] using m.onLevi_eval (MonoidHom.id L) hc MeasurableEmbedding.id f f (fun _ => rfl)

variable {U p}

include hc m in
theorem slice_nonzero (hu : IsOpen U) (hx : ∃ a ∈ U, IsConj x a) (hp : Measurable p) :
    m.slice U p ≠ 0 := by
  have : NeZero m.image := ⟨m.image_nonzero hc⟩
  have hmem : ∀ᵐ a ∂m.image, a ∈ m.image.support := Measure.support_mem_ae
  obtain ⟨z,hz,hxz⟩ := (hmem.and (m.image_orbit hc)).exists
  obtain ⟨a,ha,hxa⟩ := hx
  obtain ⟨g,hg⟩ := isConj_iff.mp (hxz.symm.trans hxa)
  have ht : Continuous (fun b : L => (g⁻¹)⁻¹ * b * g⁻¹) :=
    (continuous_const.mul continuous_id).mul_const _
  have hh : 0 < m.image ((fun b : L => (g⁻¹)⁻¹ * b * g⁻¹) ⁻¹' U) := by
    apply (Measure.mem_support_iff_forall z).mp hz
    exact (hu.preimage ht).mem_nhds (by simpa [hg] using ha)
  rw [← Measure.map_apply ht.measurable hu.measurableSet, m.image_invariant hc g⁻¹] at hh
  exact (Measure.map_ne_zero_iff hp.aemeasurable).mpr (mt Measure.restrict_eq_zero.mp hh.ne')

variable [TopologicalSpace M] [BorelSpace M]

include hc m in
theorem slice_finite [T2Space M] [IsFiniteMeasureOnCompacts m.image] (hp : Measurable p)
    (hb : ∀ C : Set M, IsCompact C → ∃ K : Set L, IsCompact K ∧
      ∀ a, IsConj x a → a ∈ U → p a ∈ C → a ∈ K) : IsFiniteMeasureOnCompacts (m.slice U p) := by
  constructor
  intro C hC
  obtain ⟨K,hK,h⟩ := hb C hC
  rw [slice, Measure.map_apply hp hC.measurableSet, Measure.restrict_apply (hp hC.measurableSet)]
  refine lt_of_le_of_lt (measure_mono_ae ?_) hK.measure_lt_top
  filter_upwards [m.image_orbit hc] with a ha ha' using h a ha ha'.2 ha'.1

variable [Group M] [IsTopologicalGroup M]

include hc m in
theorem slice_invariant (hu : IsOpen U) (hp : Measurable p)
    (hl : ∀ g : M, ∃ l : L, (∀ a, l⁻¹ * a * l ∈ U ↔ a ∈ U) ∧
      ∀ a, IsConj x a → g⁻¹ * p a * g = p (l⁻¹ * a * l)) :
    ConjugacyInvariant (m.slice U p) := by
  intro g
  obtain ⟨l,hu',hl'⟩ := hl g
  let c := fun a : L => l⁻¹ * a * l
  have hm : Measurable c := ((continuous_const.mul continuous_id).mul_const l).measurable
  have hg : Measurable (fun b : M => g⁻¹ * b * g) :=
    ((continuous_const.mul continuous_id).mul_const g).measurable
  have hpre : c ⁻¹' U = U := Set.ext hu'
  have inv : (m.image.restrict U).map c = m.image.restrict U := by
    have he := Measure.restrict_map (μ := m.image) hm hu.measurableSet
    rw [hpre, show m.image.map c = m.image from m.image_invariant hc l] at he
    exact he.symm
  unfold slice
  rw [Measure.map_map hg hp, Measure.map_congr (g := p ∘ c) ?_, ← Measure.map_map hp hm, inv]
  filter_upwards [ae_restrict_of_ae (m.image_orbit hc)] with a ha using hl' a ha

variable [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]

include hc m in
/-- If the projection of the orbit belongs to a single class, restricting to an
open set meeting the orbit gives a strictly positive multiple of its orbital integral. -/
theorem eval_slice [IsFiniteMeasureOnCompacts m.image] {y : M} (n : QuotientMeasure y)
    (hu : IsOpen U) (hx : ∃ a ∈ U, IsConj x a) (hp : Measurable p)
    (hb : ∀ C : Set M, IsCompact C → ∃ K : Set L, IsCompact K ∧
      ∀ a, IsConj x a → a ∈ U → p a ∈ C → a ∈ K)
    (hl : ∀ g : M, ∃ l : L, (∀ a, l⁻¹ * a * l ∈ U ↔ a ∈ U) ∧
      ∀ a, IsConj x a → g⁻¹ * p a * g = p (l⁻¹ * a * l))
    (ho : ∀ a, IsConj x a → IsConj y (p a)) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ (f : M → ℂ), Continuous f → ∀ F : L → ℂ,
      (∀ a, IsConj x a → F a = U.indicator (f ∘ p) a) →
      m.eval F = ((c : ℝ) : ℂ) * n.eval f := by
  have := m.slice_finite hc hp hb
  have hinv := m.slice_invariant hc hu hp hl
  have hne := m.slice_nonzero hc hu hx hp
  have hmem : ∀ᵐ a ∂m.slice U p, IsConj y a := by
    apply ae_map_iff hp.aemeasurable (hc y _ hinv).2.1 |>.mpr
    filter_upwards [ae_restrict_of_ae (m.image_orbit hc)] with a ha using ho a ha
  obtain ⟨c,he,hc'⟩ := ((hc y _ hinv).2.2 n).2
  have hr := Measure.restrict_eq_self_of_ae_mem (s := {a | IsConj y a}) hmem
  rw [hr] at he
  refine ⟨c,hc'.mpr ?_,fun f hf F hF => ?_⟩
  · intro h
    exact hne (hr.symm.trans (Measure.restrict_eq_zero.mpr h))
  · rw [← m.image_eval hc, ← n.image_eval hc]
    have heq : F =ᵐ[m.image] U.indicator (f ∘ p) := (m.image_orbit hc).mono hF
    rw [integral_congr_ae heq, integral_indicator hu.measurableSet]
    change (∫ a in U, f (p a) ∂m.image) = _
    rw [← integral_map hp.aemeasurable hf.aestronglyMeasurable]
    change (∫ a, f a ∂m.slice U p) = _
    rw [he, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]
    rfl

end Langlands.Stabilization.Geometric.OrbitalLift.QuotientMeasure
