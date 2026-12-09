import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialGeneration
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Topology

/-! # Haar measure of analytic zero sets in linear Lie groups -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.Measure NormedSpace Set
open scoped Topology

namespace Langlands.LinearLieGroup

private theorem ae_ne_zero_of_analytic_real {f : ℝ → ℝ}
    (hf : ∀ t, AnalyticAt ℝ f t) (hne : f 1 ≠ 0) : ∀ᵐ t : ℝ ∂volume, f t ≠ 0 := by
  have han : AnalyticOnNhd ℝ f univ := fun t _ => hf t
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hz | he
  · exact (hne (hz (mem_univ 1))).elim
  · have hm := ae_restrict_le_codiscreteWithin (μ := volume) (U := univ) MeasurableSet.univ he
    rw [Measure.restrict_univ] at hm
    exact hm

private theorem ae_ne_zero_of_analytic_curves {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsMulLeftInvariant μ] [SigmaFinite μ] {f : G → ℝ} (hf : Continuous f)
    (hcurve : ∀ g : G, ∃ c : ℝ → G, Continuous c ∧ c 0 = 1 ∧ f (c 1 * g) ≠ 0 ∧
      ∀ x t, AnalyticAt ℝ (fun s => f (c s * x)) t) :
    ∀ᵐ g ∂μ, f g ≠ 0 := by
  simp only [ae_iff, not_ne_iff]
  let Z := {x : G | f x = 0}
  change μ Z = 0
  refine measure_null_of_locally_null Z fun g _ => ?_
  obtain ⟨c, hc, hc0, hc1, han⟩ := hcurve g
  let U := {x : G | f (c 1 * x) ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (hf.comp (continuous_const.mul continuous_id))
  have hgU : g ∈ U := hc1
  have hmeas : MeasurableSet {z : G × ℝ | z.1 ∈ U → f (c z.2 * z.1) ≠ 0} := by
    have he : {z : G × ℝ | z.1 ∈ U → f (c z.2 * z.1) ≠ 0} =
        (Prod.fst ⁻¹' U)ᶜ ∪ {z : G × ℝ | f (c z.2 * z.1) ≠ 0} := by
      ext z
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [he]
    exact (hU.measurableSet.preimage measurable_fst).compl.union
      (isOpen_ne.preimage (hf.comp ((hc.comp continuous_snd).mul continuous_fst))).measurableSet
  have ha : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂μ, x ∈ U → f (c t * x) ≠ 0 := by
    apply (ae_ae_comm hmeas).mp
    exact ae_of_all μ fun x => by
      by_cases hx : x ∈ U
      · exact (ae_ne_zero_of_analytic_real (han x) hx).mono fun _ ht _ => ht
      · exact ae_of_all _ fun _ h => (hx h).elim
  have hT : {z : ℝ × G | (c z.1)⁻¹ * z.2 ∈ U} ∈ 𝓝 ((0 : ℝ), g) := by
    have hcont : Continuous (fun z : ℝ × G => (c z.1)⁻¹ * z.2) :=
      (hc.comp continuous_fst).inv.mul continuous_snd
    have hmem : (c 0)⁻¹ * g ∈ U := by simpa only [hc0, inv_one, one_mul] using hgU
    exact (hU.preimage hcont).mem_nhds hmem
  rw [nhds_prod_eq] at hT
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp hT
  obtain ⟨t, htV, ht⟩ := ((frequently_ae_mem_iff.mpr
    (ne_of_gt (volume.measure_pos_of_mem_nhds hV))).and_eventually ha).exists
  refine ⟨W ∩ Z, inter_mem (mem_nhdsWithin_of_mem_nhds hW) self_mem_nhdsWithin, ?_⟩
  rw [← measure_preimage_mul μ (c t)]
  refine measure_mono_null ?_ (mem_ae_iff.mp ht)
  intro x hx hgood
  have hxW : c t * x ∈ W := hx.1
  have hxU : (c t)⁻¹ * (c t * x) ∈ U := hVW (show (t, c t * x) ∈ V ×ˢ W from ⟨htV, hxW⟩)
  exact hgood (by simpa only [inv_mul_cancel_left] using hxU) hx.2

namespace IsExpLieAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {H : Subgroup Aˣ} {L : Submodule ℝ A} (h : IsExpLieAlgebra H L)

include h in
private theorem exists_analytic_curve (g : H) (hg : g ∈ connectedComponent (1 : H)) :
    ∃ c : ℝ → H, Continuous c ∧ c 0 = 1 ∧ c 1 = g ∧
      ∀ t, AnalyticAt ℝ (fun s => ((c s : Aˣ) : A)) t := by
  let E (g : H) := ∃ c : ℝ → H, Continuous c ∧ c 0 = 1 ∧ c 1 = g ∧
    (∀ t, AnalyticAt ℝ (fun s => ((c s : Aˣ) : A)) t) ∧
    ∀ t, AnalyticAt ℝ (fun s => (((c s)⁻¹ : Aˣ) : A)) t
  let K : Subgroup H :=
    { carrier := {g | E g}
      one_mem' := ⟨fun _ => 1, continuous_const, rfl, rfl, fun _ => analyticAt_const,
        fun _ => analyticAt_const⟩
      mul_mem' := by
        rintro x y ⟨c, hc, hc0, hc1, hca, hcai⟩ ⟨d, hd, hd0, hd1, hda, hdai⟩
        refine ⟨fun t => c t * d t, hc.mul hd, by simp only [hc0, hd0, mul_one],
          by simp only [hc1, hd1], ?_, ?_⟩
        · intro t
          simp only [Subgroup.coe_mul, Units.val_mul]
          exact (hca t).mul (hda t)
        · intro t
          simp only [mul_inv_rev, Subgroup.coe_mul, Units.val_mul]
          exact (hdai t).mul (hcai t)
      inv_mem' := by
        rintro x ⟨c, hc, hc0, hc1, hca, hcai⟩
        exact ⟨fun t => (c t)⁻¹, hc.inv, by simp only [hc0, inv_one], by simp only [hc1], hcai,
          fun t => by simpa only [Subgroup.coe_inv, inv_inv] using hca t⟩ }
  have hexp : range h.expG ⊆ K := by
    rintro _ ⟨X, rfl⟩
    have ha (Y : L) (t : ℝ) : AnalyticAt ℝ (fun s => ((h.expG (s • Y) : Aˣ) : A)) t := by
      simp only [coe_expG, SetLike.val_smul]
      exact (exp_analytic _).comp (analyticAt_id.smul analyticAt_const)
    refine ⟨fun t => h.expG (t • X), h.continuous_expG.comp (continuous_id.smul continuous_const),
      ?_, by simp only [one_smul], ha X, ?_⟩
    · apply Subtype.ext
      apply Units.ext
      simp only [zero_smul, coe_expG, ZeroMemClass.coe_zero, exp_zero, OneMemClass.coe_one,
        Units.val_one]
    · intro t
      simpa only [smul_neg, h.expG_neg, Subgroup.coe_inv] using ha (-X) t
  have hg' : g ∈ Subgroup.closure (range h.expG) := by
    rw [h.closure_range_expG]
    exact hg
  have hgK : g ∈ K := ((Subgroup.closure_le _).mpr hexp) hg'
  obtain ⟨c, hc, hc0, hc1, hca, _⟩ := hgK
  exact ⟨c, hc, hc0, hc1, hca⟩

variable [FiniteDimensional ℝ A]

include h in
/-- An analytic function nonzero somewhere on each connected component of a linear Lie group
has a Haar-null zero set. -/
theorem ae_ne_zero_of_analytic [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsHaarMeasure μ] {f : A → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hne : ∀ g : H, ∃ x ∈ connectedComponent g, f (x : Aˣ) ≠ 0) :
    ∀ᵐ x : H ∂μ, f (x : Aˣ) ≠ 0 := by
  let := secondCountableTopology_subgroup H
  let := h.locallyCompactSpace
  refine ae_ne_zero_of_analytic_curves μ (hf.continuous.comp (continuous_val_val H)) ?_
  intro g
  obtain ⟨x, hx, hfx⟩ := hne g
  have hxc : x * g⁻¹ ∈ connectedComponent (1 : H) := by
    have he := (continuous_mul_const g⁻¹).image_connectedComponent_subset g
      (show x * g⁻¹ ∈ (fun y => y * g⁻¹) '' connectedComponent g from ⟨x, hx, rfl⟩)
    simpa only [mul_inv_cancel] using he
  obtain ⟨c, hc, hc0, hc1, hca⟩ := h.exists_analytic_curve (x * g⁻¹) hxc
  refine ⟨c, hc, hc0, by simpa only [hc1, inv_mul_cancel_right] using hfx, ?_⟩
  intro y t
  simp only [Subgroup.coe_mul, Units.val_mul]
  exact (hf _ (mem_univ _)).comp ((hca t).mul analyticAt_const)

end IsExpLieAlgebra

end Langlands.LinearLieGroup
