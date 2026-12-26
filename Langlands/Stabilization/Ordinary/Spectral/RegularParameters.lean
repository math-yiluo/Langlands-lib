import Langlands.Stabilization.Ordinary.Spectral.SeparatingScalars
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! A measurable carrier for the regular proper inducing parameters. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

open MeasureTheory Set Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

namespace ScalarLocalization

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
  [StandardBorelSpace Y] [StandardBorelSpace X]

private theorem image_full_finite {ν : Measure Y} [IsFiniteMeasure ν]
    {p : Y → X} (hp : Measurable p) {s : Set Y} (hs : MeasurableSet s)
    (hs' : ∀ᵐ y ∂ν, y ∈ s) :
    ∃ t : Set X, MeasurableSet t ∧ t ⊆ p '' s ∧ ∀ᵐ x ∂ν.map p, x ∈ t := by
  let := upgradeStandardBorel Y
  let := upgradeStandardBorel X
  let j (y : Y) := (y, p y)
  have hj : Measurable j := measurable_id.prodMk hp
  let b := toMeasurable (ν.map p) (p '' s)ᶜ
  have hb : MeasurableSet b := measurableSet_toMeasurable _ _
  refine ⟨bᶜ, hb.compl, ?_, ?_⟩
  · exact fun x hx => Classical.byContradiction fun h => hx (subset_toMeasurable _ _ h)
  · change ∀ᵐ x ∂ν.map p, x ∉ b
    rw [← measure_eq_zero_iff_ae_notMem]
    by_contra hn
    let G := {z : Y × X | z.1 ∈ s ∧ z.2 = p z.1 ∧ z.2 ∈ b}
    have hm : MeasurableSet G := (measurable_fst hs).inter
      ((measurableSet_eq_fun measurable_snd (hp.comp measurable_fst)).inter (measurable_snd hb))
    have hpos : 0 < ν.map j G := by
      have he : j ⁻¹' G = s ∩ p ⁻¹' b := by ext; simp [G, j]
      rw [Measure.map_apply hj hm, he, Measure.measure_inter_eq_of_ae hs',
        ← Measure.map_apply hp hb]
      exact pos_of_ne_zero hn
    obtain ⟨K, hK, hcomp, hposK⟩ := hm.exists_lt_isCompact hpos
    have hproj : MeasurableSet (Prod.snd '' K) := (hcomp.image continuous_snd).measurableSet
    have he : (p '' s)ᶜ ∩ (Prod.snd '' K) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨hx, z, hz, rfl⟩
      exact hx ⟨z.1, (hK hz).1, (hK hz).2.1.symm⟩
    have hz : ν.map p (b ∩ (Prod.snd '' K)) = 0 := by
      unfold b
      rw [Measure.measure_toMeasurable_inter hproj (measure_ne_top _ _),
        he, measure_empty]
    have hsub : K ⊆ Prod.snd ⁻¹' (b ∩ (Prod.snd '' K)) :=
      fun z hz => ⟨(hK hz).2.2, z, hz, rfl⟩
    apply hposK.ne'
    apply measure_mono_null hsub
    rw [Measure.map_apply hj (measurable_snd (hb.inter hproj))]
    rwa [Measure.map_apply hp (hb.inter hproj)] at hz

/-- An almost everywhere measurable map between standard Borel spaces
sends a conull set onto a set containing a measurable conull subset
for the pushforward. No measurability of the given set is required. -/
theorem image_full {μ : Measure Y} [SFinite μ] {p : Y → X} (hp : AEMeasurable p μ)
    {s : Set Y} (hs : ∀ᵐ y ∂μ, y ∈ s) :
    ∃ t : Set X, MeasurableSet t ∧ t ⊆ p '' s ∧ ∀ᵐ x ∂μ.map p, x ∈ t := by
  obtain ⟨ν, hν, hμν, hνμ⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  have hg : ∀ᵐ y ∂μ, y ∈ s ∧ p y = hp.mk p y := hs.and hp.ae_eq_mk
  obtain ⟨r, hr, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hc : ∀ᵐ y ∂ν, y ∈ rᶜ := measure_eq_zero_iff_ae_notMem.mp (hνμ hz)
  obtain ⟨t, ht, ht', h⟩ := image_full_finite hp.measurable_mk hm.compl hc
  refine ⟨t, ht, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := ht' hx
    have hgood : y ∈ s ∧ p y = hp.mk p y := Classical.byContradiction (fun h => hy (hr h))
    exact ⟨y, hgood⟩
  · rw [Measure.map_congr hp.ae_eq_mk]
    exact (ae_map_iff hp.measurable_mk.aemeasurable ht).mpr
      (((ae_map_iff hp.measurable_mk.aemeasurable ht).mp h).filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr hμν))

end ScalarLocalization

namespace UnitaryExpansion

open LeviInputs.Level ScalarLocalization
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

universe w u v
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {Q : B.Spectra.{u}} {t : ℝ}
    (E : UnitaryExpansion.{w,u,v} L Q t)

def good {M : S.Levi} (h : M < S.ambient) (ρ : E.families.disc M) :
    Set (L.RelativeTwists h.le) :=
  {ξ | E.families.constituents h.le ρ ξ = {E.families.branch h.le ρ ξ} ∧
    E.outside.Regular h.le ρ ξ (E.families.branch h.le ρ ξ)}

theorem good_ae {M : S.Levi} (h : M < S.ambient) (ρ : E.families.disc M) :
    ∀ᵐ ξ ∂E.families.axis h.le, ξ ∈ E.good h ρ :=
  (E.families.regular h.le ρ).and (E.regular M h.le ρ)

abbrev Parameters :=
  Σ M : ↥(Set.Iio S.ambient), Σ ρ : E.families.disc M.val, ↥(E.good M.property ρ)

def label (x : E.Parameters) : L.Rep S.ambient :=
  E.families.branch x.1.property.le x.2.1 x.2.2.val

def coordinates {M : S.Levi} (h : M ≤ S.ambient) :
    L.RelativeTwists h ≃ₜ ↥(E.outside.a M ⊓ (E.outside.a S.ambient)ᗮ) :=
  ⟨(E.outside.parameter h).toEquiv, E.outside.continuous h, E.outside.continuous_inv h⟩

include E in
theorem polish {M : S.Levi} (h : M ≤ S.ambient) : PolishSpace (L.RelativeTwists h) :=
  (E.coordinates h).isClosedEmbedding.polishSpace

instance parametersSecondCountable : SecondCountableTopology E.Parameters := by
  have : ∀ (M : ↥(Set.Iio S.ambient)) (ρ : E.families.disc M.val),
      SecondCountableTopology ↥(E.good M.property ρ) := by
    intro M ρ
    have := E.polish M.property.le
    infer_instance
  unfold Parameters
  infer_instance

variable [StandardBorelSpace (L.Rep S.ambient)]

theorem carrier :
    ∃ s : Set (L.Rep S.ambient), MeasurableSet s ∧ s ⊆ Set.range E.label ∧
      ∀ᵐ π ∂E.properμ, π ∈ s := by
  have branch (M : ↥(Set.Iio S.ambient)) (ρ : E.families.disc M.val) :
      ∃ s : Set (L.Rep S.ambient), MeasurableSet s ∧ s ⊆ Set.range E.label ∧
        ∀ᵐ π ∂(E.families.axis M.property.le).map (E.families.branch M.property.le ρ), π ∈ s := by
    have hp := E.polish M.property.le
    have hb : StandardBorelSpace (L.RelativeTwists M.property.le) := standardBorel_of_polish
    have hc := (E.coordinates M.property.le).isClosedEmbedding.sigmaCompactSpace
    have hh := E.families.haar M.property.le
    have hfin := hh.toIsFiniteMeasureOnCompacts
    have hsf := SigmaFinite.of_isFiniteMeasureOnCompacts (E.families.axis M.property.le)
    have sf {α : Type} [MeasurableSpace α] (μ : Measure α) (_ : SigmaFinite μ) :
        SFinite μ := inferInstance
    have hsmall := sf _ hsf
    obtain ⟨s, hs, hsub, ha⟩ := image_full (μ := E.families.axis M.property.le)
      (E.families.measurable M.property.le ρ)
      (E.good_ae M.property ρ)
    refine ⟨s, hs, fun π hπ => ?_, ha⟩
    obtain ⟨ξ, hξ, rfl⟩ := hsub hπ
    exact ⟨⟨M, ρ, ξ, hξ⟩, rfl⟩
  choose s hs hsub ha using branch
  refine ⟨⋃ M, ⋃ ρ, s M ρ, MeasurableSet.iUnion fun M => MeasurableSet.iUnion (hs M),
    iUnion_subset fun M => iUnion_subset (hsub M), ?_⟩
  rw [properμ, ContinuousInduction.properMeasure, ae_finsetSum_measure_iff]
  intro M hM
  rw [InducingFamilies.part]
  split
  next h =>
    apply Measure.ae_smul_measure
    rw [InducingFamilies.induced, Measure.ae_sum_iff]
    intro ρ
    let m : ↥(Set.Iio S.ambient) := ⟨M, lt_of_le_of_ne h (Finset.mem_erase.mp hM).1⟩
    filter_upwards [ha m ρ] with π hπ using mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨ρ,hπ⟩⟩
  next => simp

/-- Detection and separation are required only for labels arising on regular
proper axes. Continuity of the detecting trace is imposed on the induced
trace, including all constituents at reducibility points. -/
structure SeparationOnOrbits : Prop where
  detect : ∀ π ∈ Set.range E.label, ∃ f : L.Tests S.ambient, E.transform f π ≠ 0 ∧
    ∀ (M : S.Levi) (h : M < S.ambient) (ρ : E.families.disc M),
      Continuous (E.families.inducedValue h.le (E.transform f) ρ)
  separate : ∀ π ∈ Set.range E.label, ∀ τ ∈ Set.range E.label, π ≠ τ →
    ∃ a : Scalar E.properμ (E.ops.ordinary S.ambient), a.value π ≠ a.value τ ∧
      ∀ (M : S.Levi) (h : M < S.ambient) (ρ : E.families.disc M),
        Continuous (fun ξ : ↥(E.good h ρ) => a.value (E.families.branch h.le ρ ξ.val))

theorem separation (H : E.SeparationOnOrbits) :
    Separation E.properμ (E.ops.ordinary S.ambient) E.carrier.choose E.label := by
  obtain ⟨hs, hr, ha⟩ := E.carrier.choose_spec
  refine ⟨hs, ha, hr, ?_, ?_⟩
  · intro π hπ
    obtain ⟨f, hn, hc⟩ := H.detect π (hr hπ)
    refine ⟨f, ?_, hn⟩
    apply continuous_sigma
    intro M
    apply continuous_sigma
    intro ρ
    refine ((hc M.val M.property ρ).comp
      (continuous_subtype_val (p := fun ξ => ξ ∈ E.good M.property ρ))).congr ?_
    intro ξ
    change E.families.inducedValue M.property.le (E.transform f) ρ ξ.val =
      E.transform f (E.families.branch M.property.le ρ ξ.val)
    simp [InducingFamilies.inducedValue, ξ.property.1]
  · intro π hπ τ hτ hne
    obtain ⟨a, hn, hc⟩ := H.separate π (hr hπ) τ (hr hτ) hne
    exact ⟨a, continuous_sigma fun M => continuous_sigma fun ρ => hc M.val M.property ρ, hn⟩

def localized (H : E.SeparationOnOrbits) : TestLocalization E.properμ E.transform :=
  E.localization (E.separation H).generators

theorem recover_on_orbits (H : E.SeparationOnOrbits)
    (hn : ∀ {M : S.Levi} (h : M < S.ambient), Nontrivial (L.RelativeTwists h.le))
    (A : ContinuousInduction E.families S.ambient)
    (ha : ∀ {M : S.Levi} (h : M < S.ambient), A.Regular h.le)
    (models : ∀ M < S.ambient, ∀ ρ : E.families.disc M,
      FibreModel (E.labels.labels M) (E.labels.classes M ρ))
    (profiles : ∀ M < S.ambient, (E.labels.component M).FiniteProfiles t)
    (hi : ∀ f, Integrable (fun π => A.proper π * E.transform f π) E.properμ)
    (he : ∀ f, ∫ π, A.proper π * E.transform f π ∂E.properμ = E.induced f) :
    A.proper = E.difference :=
  E.recover (E.families.countable S.ambient).measurableSet hn A ha models profiles
    (E.localized H) hi he

end UnitaryExpansion
end Langlands.Stabilization.Ordinary.Spectral
