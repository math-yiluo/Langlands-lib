import Langlands.Endoscopy.Generic.StrictDensity
import Langlands.Analysis.Local.StrictDerivativeBallChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Metric Filter
open scoped Topology

universe u v w k

private theorem density_near_zero {F : Type k} [NontriviallyNormedField F]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace F E] [IsUltrametricDist E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → E) (A : E ≃L[F] E) (h : HasStrictFDerivAt f (A : E →L[F] E) 0) (hz : f 0 = 0) :
    ∃ U ∈ 𝓝 (0 : E), ∀ K ⊆ U, IsCompact K → IsCompact (f '' K) ∧
      addEquivAddHaarChar A.toContinuousAddEquiv • μ K = μ (f '' K) := by
  let d := h.toOpenPartialHomeomorph f
  obtain ⟨R, hR, hB⟩ := Analysis.exists_strictDerivative_ballChart μ f A h hz
  have hs : d.source ∈ 𝓝 (0 : E) := d.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, hra⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (ball_mem_nhds (0 : E) hR))
  let B := closedBall (0 : E) (min r R)
  have hr' := lt_min hr hR
  have hsub : B ⊆ d.source := (closedBall_subset_closedBall (min_le_left r R)).trans
    (hra.trans Set.inter_subset_left)
  have hc : ContinuousOn f B := d.continuousOn.mono hsub
  have hi : Set.InjOn f B := d.injOn.mono hsub
  obtain ⟨-, heq, hmap⟩ := hB _ hr' (min_le_right r R)
  refine ⟨B, closedBall_mem_nhds _ hr', ?_⟩
  intro K hk hK
  have hfk := hK.image_of_continuousOn (hc.mono hk)
  refine ⟨hfk, ?_⟩
  have hmeas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hsm : (μ.map A) (f '' K) = μ K := by
    have hsmall : f '' K ⊆ A '' B := heq ▸ Set.image_mono hk
    have hval := congrArg (fun m : Measure E => m (f '' K)) hmap
    change (Measure.map f (μ.restrict B)) (f '' K) = ((μ.map A).restrict (A '' B)) (f '' K) at hval
    rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hmeas) hfk.measurableSet,
      Measure.restrict_apply' hmeas, hi.preimage_image_inter hk,
      Measure.restrict_apply hfk.measurableSet, Set.inter_eq_self_of_subset_left hsmall] at hval
    exact hval.symm
  have hscl := congrArg (fun m : Measure E => m (f '' K))
    (addEquivAddHaarChar_smul_map μ A.toContinuousAddEquiv)
  change (addEquivAddHaarChar A.toContinuousAddEquiv • μ.map A) (f '' K) = μ (f '' K) at hscl
  rw [Measure.smul_apply, hsm] at hscl
  exact hscl

theorem strictDensity : StrictDensityStatement.{u,v,w,k} := by
  intro F _ E _ _ _ _ _ _ X _ _ Y _ _ μ _ α β e t f A he ht h0 hfc h
  obtain ⟨he0, U, hu, hv⟩ := he
  obtain ⟨ht0, V, hv', hw⟩ := ht
  let g := fun z => t.symm (f (e z))
  have hz : g 0 = 0 := by simp only [g, h0, t.left_inv ht0]
  obtain ⟨B, hb, hm⟩ := density_near_zero μ g A h hz
  let d := h.toOpenPartialHomeomorph g
  let c := (e.symm.trans d).trans t
  have hc : e 0 ∈ c.source := by
    refine ⟨⟨e.map_source he0, ?_⟩, ?_⟩
    · change e.symm (e 0) ∈ d.source
      rw [e.left_inv he0]
      exact h.mem_toOpenPartialHomeomorph_source
    · change g (e.symm (e 0)) ∈ t.source
      rw [e.left_inv he0, hz]
      exact ht0
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hz] using (show Tendsto g (𝓝 0) (𝓝 (g 0)) from h.continuousAt)
  have he' : Tendsto e.symm (𝓝 (e 0)) (𝓝 0) := by
    simpa only [e.left_inv he0] using (e.continuousAt_symm (e.map_source he0)).tendsto
  have hf : f ⁻¹' t.target ∈ 𝓝 (e 0) := hfc (t.open_target.mem_nhds (h0.symm ▸ t.map_source ht0))
  obtain ⟨W, hW, hWo, hWe⟩ := mem_nhds_iff.mp
    (inter_mem hf (he' (inter_mem hu (inter_mem hb (hg hv')))))
  let r := c.restrOpen W hWo
  refine ⟨r, ⟨hc, hWe⟩, ?_, ?_⟩
  · intro x hx
    change t (t.symm (f (e (e.symm x)))) = f x
    rw [e.right_inv hx.1.1.1, t.right_inv (hW hx.2).1]
  intro K hk hK
  let L := e.symm '' K
  have hL : IsCompact L := hK.image_of_continuousOn
    (e.continuousOn_symm.mono (fun _ h => (hk h).1.1.1))
  have hs : L ⊆ U ∩ (B ∩ g ⁻¹' V) := Set.image_subset_iff.mpr fun _ h => (hW (hk h).2).2
  have hα := hv L (fun _ h => (hs h).1) hL
  have heK : e '' L = K := e.toPartialEquiv.image_symm_image_of_subset_target
    (fun _ h => (hk h).1.1.1)
  rw [heK] at hα
  obtain ⟨hgL, hμ⟩ := hm L (fun _ h => (hs h).2.1) hL
  have hβ := hw (g '' L) (Set.image_subset_iff.mpr (fun _ h => (hs h).2.2)) hgL
  have hrK : r '' K = t '' (g '' L) := by
    simp only [L, Set.image_image]
    rfl
  rw [measureReal_def, measureReal_def, hrK, hβ, hα, ← hμ, ENNReal.toReal_smul]
  rfl

end Langlands.Endoscopy.Generic
