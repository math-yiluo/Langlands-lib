import Langlands.Analysis.Local.FiberAverageTest
import Langlands.Analysis.Local.QuotientKernelCancellation

/-! # A constant fiber mass test for simultaneous Weil formulas -/

noncomputable section

namespace Langlands.QuotientIntegration.OpenProjection

open MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

variable {C G K : Type*} [Group C] [Group G] [Group K]
  [TopologicalSpace C] [TopologicalSpace G] [TopologicalSpace K]
  [IsTopologicalGroup C] [IsTopologicalGroup G] [IsTopologicalGroup K]
  [MeasurableSpace C] [MeasurableSpace G] [MeasurableSpace K]
  {L : Subgroup C} {H : Subgroup G} (p : OpenProjection L H)

/-- A pair of measurable sets with constant fiber mass above the second
set in the target subgroup and zero fiber mass elsewhere on that subgroup. -/
def FiberTest (i : K →* C) (dk : Measure K) (s : Set C) (t : Set G) (b : ℝ≥0∞) : Prop :=
  MeasurableSet s ∧ MeasurableSet t ∧ (∀ h : H, h.val ∈ t → h.val ∈ Set.range p.hom) ∧
  ∀ x : L, dk {k | i k * x.val ∈ s} = t.indicator (fun _ => b) (p.hom x.val)

/-- The ambient formula and asymptotically normalized test sets suffice for
the unrestricted subgroup formula, using the same kernel measure. -/
theorem sameKernel_of_fiberTest [BorelSpace C] [BorelSpace G] [BorelSpace K]
    [SecondCountableTopology C] [SecondCountableTopology G]
    {dc : Measure C} {dg : Measure G} {dl : Measure L} {dh : Measure H} {dk : Measure K}
    [SFinite dl] [SFinite dh] [SFinite dk] [dl.IsMulLeftInvariant] [dl.IsMulRightInvariant]
    [dh.IsMulLeftInvariant] [dh.IsInvInvariant] [dk.IsInvInvariant]
    (i : K →* C) (hi : Continuous i) (hker : ∀ k, p.hom (i k) = 1)
    (ha : ∀ f, Measurable f → ∃ A, FiberAverage i p.hom dk f A ∧
      (∫⁻ y, A y ∂dg) = ∫⁻ x, f x ∂dc)
    {ι : Type*} {l : Filter ι} [l.NeBot] {s : ι → Set C} {t : ι → Set G} {b : ι → ℝ≥0∞}
    (ht : ∀ᶠ r in l, p.FiberTest i dk (s r) (t r) (b r))
    (hm : Tendsto (fun r => (b r * (dh.map Subtype.val) (t r)).toReal /
      ((dl.map Subtype.val) (s r)).toReal) l (𝓝 1)) :
    p.SameKernel dc dl dg dh := by
  let j : K → p.hom.ker := fun k => ⟨i k, hker k⟩
  have hj : Measurable j := (hi.subtype_mk _).measurable
  have hmap (f : C → ℝ≥0∞) (hf : Measurable f) (x : C) :
      (∫⁻ k : p.hom.ker, f (k.val * x) ∂dk.map j) = ∫⁻ k, f (i k * x) ∂dk :=
    lintegral_map (hf.comp (continuous_subtype_val.mul_const x).measurable) hj
  refine ⟨dk.map j, ?_, ?_⟩
  · intro f hf
    obtain ⟨A, hA, he⟩ := ha f hf
    exact ⟨A, hA.target, hA.off, fun x => (hA.onMap x).trans (hmap f hf x).symm, he⟩
  intro f A hf hA hoff hon
  let q : L →* H := (p.hom.comp L.subtype).codRestrict H fun x => by
    change p.hom x.val ∈ H
    exact Subgroup.mem_comap.mp (p.comap.le x.property)
  let k : K →* L := i.codRestrict L fun a => by
    rw [p.comap, Subgroup.mem_comap, hker]
    exact H.one_mem
  have hq : Measurable q :=
    ((p.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hk : Measurable k := (hi.subtype_mk _).measurable
  have hr (y : H) (hy : y ∉ Set.range q) : y.val ∉ Set.range p.hom := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ L := by
      rw [p.comap, Subgroup.mem_comap, hx]
      exact y.property
    exact hy ⟨⟨x, hx'⟩, Subtype.ext hx⟩
  have hfa : FiberAverage k q dk (fun x : L => f x.val) A := by
    refine ⟨hf.comp measurable_subtype_coe, hA, fun y hy => hoff y (hr y hy), fun x => ?_⟩
    exact (hon x (q x) rfl).trans (hmap f hf x.val)
  let u : ι → L → ℝ≥0∞ := fun r x => (s r).indicator (fun _ => 1) x.val
  let v : ι → H → ℝ≥0∞ := fun r y => (t r).indicator (fun _ => b r) y.val
  have : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology (L : Set C)
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  refine FiberAverage.integral_eq_of_tendsto dl dh hk hq hfa
    (l := l) (g := u) (B := v) ?_ ?_
  · filter_upwards [ht] with r h
    obtain ⟨hs, ht', hsub, hfib⟩ := h
    refine ⟨(measurable_const.indicator hs).comp measurable_subtype_coe,
      (measurable_const.indicator ht').comp measurable_subtype_coe,
      fun y hy => Set.indicator_of_notMem (fun h => hr y hy (hsub y h)) _, fun x => ?_⟩
    change (t r).indicator (fun _ => b r) (p.hom x.val) =
      ∫⁻ a, (s r).indicator (fun _ => (1 : ℝ≥0∞)) (i a * x.val) ∂dk
    rw [lintegral_indicator_const_comp (hi.mul_const x.val).measurable hs, one_mul]
    exact (hfib x).symm
  · apply hm.congr'
    filter_upwards [ht] with r h
    dsimp only [u, v]
    rw [Measure.map_apply measurable_subtype_coe h.1, Measure.map_apply measurable_subtype_coe h.2.1,
      lintegral_indicator_const_comp measurable_subtype_coe h.2.1,
      lintegral_indicator_const_comp measurable_subtype_coe h.1, one_mul]

end Langlands.QuotientIntegration.OpenProjection
