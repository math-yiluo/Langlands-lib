import Langlands.Analysis.SeveralComplex.HolomorphicHyperplaneDivision

/-! # Holomorphic division from vanishing away from hyperplane intersections -/

noncomputable section

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem dense_nonzero_linearForm (ℓ : E →L[ℂ] ℂ) {w : E} (hw : ℓ w ≠ 0) :
    Dense {x | ℓ x ≠ 0} := by
  intro x
  by_cases hx : ℓ x = 0
  · let γ (t : ℂ) := x + t • w
    have hc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have ht : Tendsto γ (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
      simpa [γ] using (hc.continuousAt.tendsto (x := (0 : ℂ))).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [γ, hx, hw, smul_eq_mul] using ht
  · exact subset_closure hx

private theorem exists_simultaneously_nonzero_linearForms {ι : Type*}
    (S : Finset ι) (ℓ : ι → E →L[ℂ] ℂ) (h : ∀ i ∈ S, ∃ w, ℓ i w ≠ 0) :
    ∃ w, ∀ i ∈ S, ℓ i w ≠ 0 := by
  classical
  have hd : Dense {w | ∀ i ∈ S, ℓ i w ≠ 0} := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      obtain ⟨w, hw⟩ := h i (Finset.mem_insert_self _ _)
      have hDi := dense_nonzero_linearForm (ℓ i) hw
      have hDS := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      have hOpen : IsOpen {w | ℓ i w ≠ 0} := isOpen_ne_fun (ℓ i).continuous continuous_const
      have he : {w | ∀ j ∈ insert i S, ℓ j w ≠ 0} =
          {w | ℓ i w ≠ 0} ∩ {w | ∀ j ∈ S, ℓ j w ≠ 0} := by
        ext w
        simp
      rw [he]
      exact hDi.inter_of_isOpen_left hDS hOpen
  exact hd.nonempty

/-- It suffices to check vanishing on each hyperplane away from its
intersections with the other hyperplanes. Pairwise transverse forms
give a direction tangent to the given hyperplane and avoiding all the
others that contain the base point. Continuity then gives vanishing
at the intersections. -/
theorem exists_holomorphic_quotient_of_generic_hyperplane_vanishing
    [FiniteDimensional ℂ E] [CompleteSpace F] {ι : Type*}
    (S : Finset ι) (ℓ : ι → E →L[ℂ] ℂ) (c : ι → ℂ) {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : DifferentiableOn ℂ f U) (hne : ∀ i ∈ S, ℓ i ≠ 0)
    (htangent : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ w, ℓ i w = 1 ∧ ℓ j w = 0)
    (hzero : ∀ i ∈ S, ∀ x ∈ U, ℓ i x = c i →
      (∀ j ∈ S, j ≠ i → ℓ j x ≠ c j) → f x = 0) :
    ∃ q : E → F, DifferentiableOn ℂ q U ∧
      ∀ x ∈ U, (∏ i ∈ S, (ℓ i x - c i)) • q x = f x := by
  classical
  apply exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes S ℓ c hU hf hne htangent
  intro i hi x hx hxi
  let T := (ℓ i).ker
  let L (j : ι) : T →L[ℂ] ℂ := (ℓ j).comp T.subtypeL
  have hL (j : ι) (hj : j ∈ S.erase i) : ∃ w, L j w ≠ 0 := by
    obtain ⟨w, hwj, hwi⟩ :=
      htangent j (Finset.mem_of_mem_erase hj) i hi (Finset.mem_erase.mp hj).1
    exact ⟨⟨w, hwi⟩, hwj.trans_ne one_ne_zero⟩
  obtain ⟨w, hw⟩ := exists_simultaneously_nonzero_linearForms (S.erase i) L hL
  let γ (t : ℂ) := x + t • (w : E)
  have hc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto γ (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa [γ] using hc.continuousAt.tendsto (x := (0 : ℂ))
  have hti : ∀ t, ℓ i (γ t) = c i := by
    intro t
    have hwi : ℓ i w = 0 := w.property
    simp [γ, hxi, hwi, smul_eq_mul]
  have hOther : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), ∀ j ∈ S.erase i, ℓ j (γ t) ≠ c j := by
    rw [Filter.eventually_all_finset]
    intro j hj
    by_cases hjx : ℓ j x = c j
    · have hnj : ℓ j w ≠ 0 := hw j hj
      filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      simp [γ, hjx, hnj, ht, smul_eq_mul]
    · exact (ht.eventually ((isOpen_ne_fun (ℓ j).continuous continuous_const).mem_nhds hjx)).filter_mono
        nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ))
    ((hf.continuousOn.continuousAt (hU.mem_nhds hx)).tendsto.comp
      (ht.mono_left nhdsWithin_le_nhds)) tendsto_const_nhds
  filter_upwards [(ht.eventually (hU.mem_nhds hx)).filter_mono nhdsWithin_le_nhds, hOther]
    with t htU htOther
  exact hzero i hi (γ t) htU (hti t) (fun j hj hji => htOther j (Finset.mem_erase.mpr ⟨hji, hj⟩))

end Langlands.Analysis.SeveralComplex
