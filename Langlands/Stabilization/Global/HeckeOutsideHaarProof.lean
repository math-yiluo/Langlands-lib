import Langlands.Stabilization.Global.HeckeOutsideHaar

/-! # The Haar measure of the outside unit -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open MeasureTheory

namespace Langlands.Stabilization.Global

private lemma project_unit {A H : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    (p : A →ₜ* H) (i : H → A) (hi : Continuous i) (hp : Function.RightInverse i p)
    (U : Set A) (ho : IsOpen U) (hone : 1 ∈ U) (hu : ∀ h x, i h * x ∈ U ↔ x ∈ U)
    (hc : IsCompact {x | p x = 1 ∧ x ∈ U}) (M : HaarData A) (N : HaarData H) :
    let := M.measurable
    let := N.measurable
    ∃ c : ℝ, 0 < c ∧ MeasurePreserving p (M.vol.restrict U) (ENNReal.ofReal c • N.vol) := by
  let := M.measurable
  let := N.measurable
  let := M.borel
  let := N.borel
  let := M.haar
  let := N.haar
  have hmeas : Measurable p := p.continuous.measurable
  let ν := (M.vol.restrict U).map p
  have hν (E : Set H) (hE : MeasurableSet E) : ν E = M.vol (p ⁻¹' E ∩ U) := by
    unfold ν
    rw [Measure.map_apply hmeas hE,
      Measure.restrict_apply (hmeas hE)]
  have hl : ν.IsMulLeftInvariant := by
    apply (forall_measure_preimage_mul_iff ν).mp
    intro h E hE
    rw [hν _ (measurable_const_mul h hE), hν E hE, ← measure_preimage_mul M.vol (i h) (p ⁻¹' E ∩ U)]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, map_mul, hp h, hu]
  have hh : ν.IsHaarMeasure := by
    refine { toIsMulLeftInvariant := hl, lt_top_of_isCompact := ?_, open_pos := ?_ }
    · intro K hK
      rw [hν _ hK.measurableSet]
      have hq : Continuous (fun t : H × A => i t.1 * t.2) :=
        (hi.comp continuous_fst).mul continuous_snd
      apply lt_of_le_of_lt (measure_mono _) ((hK.prod hc).image hq).measure_lt_top
      rintro x ⟨hx, hux⟩
      refine ⟨(p x, (i (p x))⁻¹ * x), ⟨hx, ?_, ?_⟩, mul_inv_cancel_left _ _⟩
      · simp only [map_mul, map_inv, hp (p x), inv_mul_cancel]
      · rw [← hu (p x), mul_inv_cancel_left]
        exact hux
    · rintro E hE ⟨h, hh⟩
      rw [hν E hE.measurableSet]
      apply ((hE.preimage (show Continuous p from p.continuous)).inter ho).measure_ne_zero M.vol
      exact ⟨i h, show p (i h) ∈ E by rwa [hp h], by simpa using (hu h 1).mpr hone⟩
  refine ⟨Measure.haarScalarFactor ν N.vol, Measure.haarScalarFactor_pos_of_isHaarMeasure ν N.vol,
    p.continuous.measurable, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact Measure.isMulLeftInvariant_eq_smul ν N.vol


open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints

set_option maxHeartbeats 1000000 in
theorem heckeOutsideHaar : HeckeOutsideHaarStatement := by
  intro F _ _ G _ D τ S B hX
  let A := AdelicGroupPoints F G
  let u := D.outsideValue B.K (finitePlacesIn S)
  let good := fun x : A => ∀ p ∉ finitePlacesIn S, atPlace F G (.inr p) x ∈ B.K p
  have hz (z : D.X) : z.val = 1 := by
    exact Subgroup.mem_bot.mp (show z.val ∈ (⊥ : Subgroup A) from (le_of_eq hX) z.property)
  have hχ (z : D.X) : D.χ z = 1 := by
    rw [show z = 1 from Subtype.ext (hz z), map_one]
  have hv (x : A) : u x = if good x then 1 else 0 := by
    unfold u HeckeData.outsideValue
    split
    · rename_i h
      have ht := h.choose_spec.2.2
      rw [hz, inv_one, mul_one] at ht
      rw [ite_eq_left (show good x from ht), hχ, inv_one]
      rfl
    · rename_i h
      rw [ite_eq_right]
      intro hx
      apply h
      refine ⟨1, ?_, fun p _ => ?_, fun p hp => ?_⟩
      · rw [hz, map_one]
      · rw [hz, map_one]
      · rw [hz, inv_one, mul_one]
        exact hx p hp
  have hs (x : A) : x ∈ Function.support u ↔ good x := by
    simp [Function.mem_support, hv]
  have h1 (x : A) (hx : x ∈ Function.support u) : u x = 1 := by
    rw [hv, ite_eq_left ((hs x).mp hx)]
  obtain ⟨f, hf⟩ := B.unit
  have hcont : Continuous f.val := f.property.1.1.1
  have hcompact : IsCompact B.outsideUnits := by
    have heq : B.outsideUnits = (awayKernel F G S : Set A) ∩ f.val ⁻¹' {1} := by
      ext x
      change (_ ∧ good x) ↔ (_ ∧ f.val x = 1)
      exact and_congr_right fun hx => by rw [hf x hx]; change good x ↔ u x = 1; simp [hv]
    obtain ⟨C, hC, hbound⟩ := f.property.1.2.1
    rw [heq]
    apply hC.of_isClosed_subset ((isClosed_awayKernel F G S).inter
      (isClosed_singleton.preimage hcont))
    intro x hx
    have hfx : f.val x = 1 := hx.2
    obtain ⟨y, hy, z, he⟩ := hbound x (by rw [hfx]; exact one_ne_zero)
    rw [hz z, mul_one] at he
    exact he ▸ hy
  have hout (p : FinitePlace F) (hp : p ∉ finitePlacesIn S) : Sum.inr p ∉ S :=
    fun h => hp (Finset.mem_preimage.mpr h)
  have hopen : IsOpen (Function.support u) := by
    let q := fun x : A => ((finiteSetDecomposition F G S).symm x).2.val
    have hq : Continuous q := continuous_subtype_val.comp
      (continuous_snd.comp (finiteSetDecomposition F G S).symm.continuous)
    have he : u = f.val ∘ q := by
      funext x
      have hg : good (q x) ↔ good x := by
        unfold good q
        exact forall_congr' fun p => forall_congr' fun hp => by
          rw [atPlace_finiteSetDecomposition_symm_snd_of_not_mem F G S x (hout p hp)]
      rw [Function.comp_apply, hf (q x) ((finiteSetDecomposition F G S).symm x).2.property]
      change u x = u (q x)
      rw [hv, hv, if_congr hg rfl rfl]
    rw [he]
    exact isClosed_singleton.isOpen_compl.preimage (hcont.comp hq)
  refine ⟨fun z _ _ _ => hχ z, hcompact, hopen, hs, h1, ?_⟩
  intro H _ _ _ _ _ _ e M N
  let p : A →ₜ* H := {
    toFun := fun x => e (finiteSetProjection F G S x)
    map_one' := by simp
    map_mul' := by intros; simp
    continuous_toFun := e.continuous.comp (finiteSetProjection F G S).continuous }
  let i := fun h => finiteSetInsertion F G S (e.symm h)
  refine project_unit p i ((finiteSetInsertion F G S).continuous.comp e.symm.continuous)
    ?_ (Function.support u) hopen ?_ ?_ ?_ M N
  · intro h
    change e (finiteSetProjection F G S (finiteSetInsertion F G S (e.symm h))) = h
    rw [finiteSetProjection_insertion, e.apply_symm_apply]
  · exact (hs 1).mpr fun v _ => by rw [map_one]; exact (B.K v).one_mem
  · intro h x
    rw [hs, hs]
    unfold good i
    exact forall_congr' fun v => forall_congr' fun hv' => by
      rw [map_mul, atPlace_finiteSetInsertion_of_not_mem F G S _ (hout v hv'), one_mul]
  · have he : {x | p x = 1 ∧ x ∈ Function.support u} = B.outsideUnits := by
      ext x
      change (e (finiteSetProjection F G S x) = 1 ∧ x ∈ Function.support u) ↔
        (x ∈ awayKernel F G S ∧ good x)
      rw [hs, mem_awayKernel_iff_projection, map_eq_one_iff e e.injective]
    rwa [he]

end Langlands.Stabilization.Global
