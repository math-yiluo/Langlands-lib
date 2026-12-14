import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-! # A lower bound for pushforwards from lifted translations -/
noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped Pointwise ENNReal

namespace Langlands.Global.WeilSiegel

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [AddCommGroup Y] [AddCommGroup Z] [MeasurableAdd Y] [MeasurableAdd₂ Z]
    (μ : Measure Y) (ρ : Measure Z) [μ.IsAddLeftInvariant] [ρ.IsAddLeftInvariant]
    [SFinite μ] [SFinite ρ]

/-- The parameters at which every prescribed output shift can be realized
by an input translation from the given set. -/
def translationLocus (q : X × Y → Z) (W : Set Z) (C : Set Y) : Set X :=
  {x | ∀ w ∈ W, ∃ t ∈ C, ∀ z, q (x,t+z) = q (x,z) + w}

private theorem translate_bound (q : Y → Z) (hq : Measurable q)
    {V U : Set Y} {T W : Set Z} (hv : MeasurableSet V) (ht : MeasurableSet T)
    (hw : MeasurableSet W) (hsub : ∀ z ∈ V, ∀ u ∈ T, u - q z ∈ W)
    (hl : ∀ w ∈ W, ∃ t, ∀ z ∈ V, t+z ∈ U ∧ q (t+z) = q z + w) :
    ρ T * μ V ≤ μ (U ∩ q ⁻¹' T) * ρ W := by
  let E := (V ×ˢ W) ∩ (fun p : Y × Z => q p.1 + p.2) ⁻¹' T
  have he : MeasurableSet E := (hv.prod hw).inter
    (ht.preimage ((hq.comp measurable_fst).add measurable_snd))
  calc
    _ ≤ μ.prod ρ E := by
      rw [prod_apply he, ← lintegral_indicator_const hv]
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ V
      · rw [indicator_of_mem hz, ← measure_preimage_add ρ (q z) T]
        apply measure_mono
        intro w h
        exact ⟨⟨hz,by simpa using hsub z hz (q z+w) h⟩,h⟩
      · rw [indicator_of_notMem hz]
        exact zero_le
    _ ≤ _ := by
      rw [prod_apply_symm he, ← lintegral_indicator_const hw]
      apply lintegral_mono
      intro w
      by_cases h : w ∈ W
      · obtain ⟨t,ht'⟩ := hl w h
        rw [indicator_of_mem h, ← measure_preimage_add μ t]
        apply measure_mono
        intro z hz
        obtain ⟨hu,heq⟩ := ht' z hz.1.1
        exact ⟨hu,show q (t+z) ∈ T from heq.symm ▸ (show q z + w ∈ T from hz.2)⟩
      · dsimp only
        rw [indicator_of_notMem h, show (fun z => (z,w)) ⁻¹' E = ∅ from
          eq_empty_iff_forall_notMem.mpr fun _ hz => h hz.1.2, measure_empty]

/-- Average first over output shifts and then over lifted translations. -/
theorem translationLocus_bound (η : Measure X) (q : X × Y → Z) (hq : Measurable q)
    {K G : Set X} {C V U : Set Y} {T W : Set Z}
    (hk : MeasurableSet K) (hg : MeasurableSet G) (hv : MeasurableSet V) (hu : MeasurableSet U)
    (ht : MeasurableSet T) (hw : MeasurableSet W)
    (hsub : ∀ x ∈ K, ∀ z ∈ V, ∀ u ∈ T, u - q (x,z) ∈ W) (hU : C + V ⊆ U)
    (hl : G ⊆ K ∩ translationLocus q W C) :
    ρ T * μ V * η G ≤ η.prod μ ((K ×ˢ U) ∩ q ⁻¹' T) * ρ W := by
  rw [prod_apply ((hk.prod hu).inter (ht.preimage hq)), ← lintegral_mul_const _
    (measurable_measure_prodMk_left ((hk.prod hu).inter (ht.preimage hq))),
    ← lintegral_indicator_const hg]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ G
  · rw [indicator_of_mem hx]
    obtain ⟨hx',h⟩ := hl hx
    refine le_trans (translate_bound μ ρ (fun z => q (x,z))
      (hq.comp (measurable_const.prodMk measurable_id)) hv ht hw (hsub x hx') (U := U) ?_)
      ?_
    intro w hw'
    obtain ⟨t,ht',he⟩ := h w hw'
    exact ⟨t,fun z hz => ⟨hU (add_mem_add ht' hz),he z⟩⟩
    exact mul_le_mul_left (measure_mono (by intro z hz; exact ⟨⟨hx',hz.1⟩,hz.2⟩)) _
  · rw [indicator_of_notMem hx]
    exact zero_le

variable [TopologicalSpace X] [TopologicalSpace Y] [ContinuousAdd Y]
    [TopologicalSpace Z] [T2Space Z] [ContinuousAdd Z]

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableAdd Y] [MeasurableAdd₂ Z] in
theorem isClosed_translationLocus {q : X × Y → Z} (hq : Continuous q)
    (W : Set Z) {C : Set Y} (hc : IsCompact C) : IsClosed (translationLocus q W C) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let S := fun w : Z => {p : X × C | ∀ z, q (p.1,p.2.val+z) = q (p.1,z) + w}
  have he : translationLocus q W C = ⋂ w ∈ W, Prod.fst '' S w := by
    ext x
    simp only [translationLocus,mem_ofPred_eq,mem_iInter]
    constructor
    · intro h w hw
      obtain ⟨t,ht,he⟩ := h w hw
      exact ⟨(x,⟨t,ht⟩),he,rfl⟩
    · intro h w hw
      obtain ⟨⟨x,t⟩,ht,rfl⟩ := h w hw
      exact ⟨t,t.property,ht⟩
  rw [he]
  refine isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosedMap_fst_of_compactSpace _ ?_
  simp only [S,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

omit [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableAdd Y] [MeasurableAdd₂ Z] [TopologicalSpace X]
    [ContinuousAdd Y] [T2Space Z] [ContinuousAdd Z] in
/-- On a positive part of any positive parameter set, a single compact set
of lifts suffices for all shifts in a given compact set. -/
theorem exists_positive_translationLocus [WeaklyLocallyCompactSpace Y] [SigmaCompactSpace Y]
    (η : Measure X) (q : X × Y → Z)
    (h : ∀ᵐ x ∂η, ∃ S : Z → Y, Continuous S ∧ ∀ w z, q (x,S w+z) = q (x,z)+w)
    {K : Set X} (hk : η K ≠ 0) {W : Set Z} (hw : IsCompact W) :
    ∃ C : Set Y, IsCompact C ∧ η (K ∩ translationLocus q W C) ≠ 0 := by
  let C := CompactExhaustion.choice Y
  by_contra! h0
  have hn := measure_iUnion_null fun n => h0 (C n) (C.isCompact n)
  obtain ⟨x,hx,⟨S,hs,he⟩,hx'⟩ := exists_mem_of_measure_ne_zero_of_ae hk
    (ae_restrict_of_ae (h.and (measure_eq_zero_iff_ae_notMem.mp hn)))
  obtain ⟨n,hsn⟩ := C.exists_superset_of_isCompact (hw.image hs)
  exact hx' (mem_iUnion.mpr ⟨n,hx,fun w h' => ⟨S w,hsn (mem_image_of_mem S h'),he w⟩⟩)

end Langlands.Global.WeilSiegel
