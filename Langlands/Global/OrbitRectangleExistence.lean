import Langlands.Global.OrbitRectangle

/-! # Choosing finite positive rectangles in orbit coordinates -/
noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace
open scoped ENNReal NNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {H K X : Type*} [Group H] [Group K] (j : K →* H) (p : H → X)

/-- The part over `W` with stabilizer coordinate in `E`, relative to a section `c`. -/
def sectionRectangle (c : X → H) (E : Set K) (W : Set X) : Set H :=
  p ⁻¹' W ∩ (fun y => y * (c (p y))⁻¹) ⁻¹' (j '' E)

theorem isOrbitRectangle_sectionRectangle (hi : Function.Injective j)
    (hf : ∀ k y, p (j k * y) = p y) (c : X → H) (E : Set K) (W : Set X)
    (hc : ∀ x ∈ W, p (c x) = x) : IsOrbitRectangle j p (sectionRectangle j p c E W) E W := by
  refine ⟨fun _ h => h.1,fun x hx => ⟨c x,hc x hx,fun k => ?_⟩⟩
  simp only [sectionRectangle,mem_inter_iff,mem_preimage,hf,hc x hx,hx,true_and,
    mul_inv_cancel_right,hi.mem_set_image]

private theorem eventually_pos {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} (hμ : μ ≠ 0)
    (S : ℕ → Set Z) (hm : Monotone S) (h : ∀ᵐ z ∂μ, ∃ n, z ∈ S n) :
    ∀ᶠ n in atTop, μ (S n) ≠ 0 := by
  have he : ∃ n, μ (S n) ≠ 0 := by
    by_contra! h0
    have hl := measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null h0)
    obtain ⟨z,_,⟨n,hn⟩,hz⟩ := exists_mem_of_measure_ne_zero_of_ae
      (measure_univ_eq_zero.not.mpr hμ) (ae_restrict_of_ae (h.and hl))
    exact hz (mem_iUnion.mpr ⟨n,hn⟩)
  obtain ⟨n,hn⟩ := he
  exact (eventually_ge_atTop n).mono fun _ hle h0 => hn (measure_mono_null (hm hle) h0)

variable [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace K] [LocallyCompactSpace K] [SigmaCompactSpace K] [MeasurableSpace K]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure H) (κ : Measure K) (ξ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts κ] [IsFiniteMeasureOnCompacts ξ]

/-- For nonzero measures and a conull orbit there is a measurable orbit rectangle
with all three masses positive and finite. -/
theorem exists_positive_orbitRectangle (hμ : μ ≠ 0) (hκ : κ ≠ 0) (hξ : ξ ≠ 0)
    (hj : Continuous j) (hi : Function.Injective j) (hp : Continuous p)
    (hr : ∀ᵐ x ∂ξ, x ∈ range p) (hfix : ∀ k y, p (j k * y) = p y)
    (hfib : ∀ y z, p y = p z → ∃ k, y = j k * z) :
    ∃ (R : Set H) (E : Set K) (W : Set X), IsOrbitRectangle j p R E W ∧
      MeasurableSet R ∧ MeasurableSet W ∧ μ R ≠ 0 ∧ μ R ≠ ∞ ∧
      κ E * ξ W ≠ 0 ∧ κ E * ξ W ≠ ∞ := by
  obtain ⟨c,hc,hs⟩ := exists_measurable_orbit_section p hp
  let E := CompactExhaustion.choice K
  let L := CompactExhaustion.choice H
  let W := fun n => p '' L n ∩ c ⁻¹' L n
  let R := fun n => sectionRectangle j p c (E n) (W n)
  have hW : Monotone W := fun _ _ h => inter_subset_inter (image_mono (L.subset h))
    (preimage_mono (L.subset h))
  have hR : Monotone R := fun _ _ h => inter_subset_inter (preimage_mono (hW h))
    (preimage_mono (image_mono (E.subset h)))
  have hw (x) (hx : x ∈ range p) : ∃ n, x ∈ W n := by
    obtain ⟨n,hn⟩ := L.exists_mem (c x)
    exact ⟨n,⟨c x,hn,hs x hx⟩,hn⟩
  have hpos := eventually_pos hξ W hW (hr.mono hw)
  have he := eventually_pos hκ E (fun _ _ h => E.subset h) (Eventually.of_forall E.exists_mem)
  have hr' : ∀ᶠ n in atTop, μ (R n) ≠ 0 := by
    apply eventually_pos hμ R hR
    refine Eventually.of_forall fun y => ?_
    obtain ⟨n,hn⟩ := hw (p y) (mem_range_self _)
    obtain ⟨k,hk⟩ := hfib y (c (p y)) (hs _ (mem_range_self _)).symm
    obtain ⟨m,hm⟩ := E.exists_mem k
    refine ⟨max n m,hW (le_max_left _ _) hn,k,E.subset (le_max_right _ _) hm,?_⟩
    exact (eq_mul_inv_iff_mul_eq.mpr hk.symm)
  obtain ⟨n,hn,he',hw'⟩ := (hr'.and (he.and hpos)).exists
  have hWm : MeasurableSet (W n) := ((L.isCompact n).image hp).measurableSet.inter
    (hc (L.isCompact n).measurableSet)
  have hRm : MeasurableSet (R n) := (hp.measurable hWm).inter
    ((measurable_id.mul (hc.comp hp.measurable).inv) ((E.isCompact n).image hj).measurableSet)
  have hsub : R n ⊆ (j '' E n) * L n := fun y hy =>
    ⟨_,hy.2,_,hy.1.2,inv_mul_cancel_right y (c (p y))⟩
  refine ⟨R n,E n,W n,isOrbitRectangle_sectionRectangle j p hi hfix c _ _
    (fun x hx => hs x (image_subset_range _ _ hx.1)),hRm,hWm,hn,?_,mul_ne_zero he' hw',?_⟩
  · exact ((measure_mono hsub).trans_lt (((E.isCompact n).image hj).mul (L.isCompact n)).measure_lt_top).ne
  · exact ENNReal.mul_ne_top (E.isCompact n).measure_lt_top.ne
      ((measure_mono inter_subset_left).trans_lt ((L.isCompact n).image hp).measure_lt_top).ne

/-- Rescale the stabilizer measure to realize the rectangle identity, preserving
bi-invariance and finite covolume of the discrete subgroup. -/
theorem exists_normalized_orbitRectangle [MeasurableMul K] [SFinite κ]
    [κ.IsMulLeftInvariant] [κ.IsMulRightInvariant]
    (hμ : μ ≠ 0) (hκ : κ ≠ 0) (hξ : ξ ≠ 0)
    (hj : Continuous j) (hi : Function.Injective j) (hp : Continuous p)
    (hr : ∀ᵐ x ∂ξ, x ∈ range p) (hfix : ∀ k y, p (j k * y) = p y)
    (hfib : ∀ y z, p y = p z → ∃ k, y = j k * z)
    {Γ : Subgroup K} {D : Set K} (hD : IsFundamentalDomain Γ D κ) (hfin : κ D ≠ ∞) :
    ∃ (κ' : Measure K) (R : Set H) (E : Set K) (W : Set X),
      κ'.IsMulLeftInvariant ∧ κ'.IsMulRightInvariant ∧ SFinite κ' ∧
      IsFundamentalDomain Γ D κ' ∧ κ' D ≠ ∞ ∧ IsOrbitRectangle j p R E W ∧
      MeasurableSet R ∧ MeasurableSet W ∧ μ R ≠ 0 ∧ μ R ≠ ∞ ∧ κ' E * ξ W = μ R := by
  obtain ⟨R,E,W,hR,hm,hw,h0,hf,ha,hb⟩ :=
    exists_positive_orbitRectangle j p μ κ ξ hμ hκ hξ hj hi hp hr hfix hfib
  let r := μ R / (κ E * ξ W)
  have hrf : r ≠ ∞ := ENNReal.div_ne_top hf ha
  refine ⟨r • κ,R,E,W,inferInstance,inferInstance,inferInstance,hD.mono smul_absolutelyContinuous,
    ?_,hR,hm,hw,h0,hf,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top hrf hfin
  · rw [Measure.smul_apply,smul_eq_mul,mul_assoc]
    exact ENNReal.div_mul_cancel ha hb

end Langlands.Global.WeilSiegel
