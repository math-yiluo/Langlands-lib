import Langlands.Analysis.Local.OpenHomWeilNormalization
import Langlands.Analysis.Local.QuotientFiberMass
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # Weil integration on the two sides of a kernel -/

noncomputable section

set_option autoImplicit false

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (q : G →* D) (J : Subgroup G) [MeasurableSpace J] [BorelSpace J]
  [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
  (μG : Measure G) (μD : Measure D)

/-- The compatible quotient by `J` realizes `q` with the prescribed target measure. -/
def IsWeilProjection (μJ : Measure J) [μJ.IsMulRightInvariant] : Prop :=
  ∃ (ν : Measure (LeftQuotient J)) (e : LeftQuotient J ≃ₜ D),
    IsCompatible J μG μJ ν ∧ (∀ g, e (leftQuotientMap J g) = q g) ∧
      MeasurePreserving e ν μD

variable [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μD.IsHaarMeasure]

/-- Select the kernel normalization realizing a given target Haar measure. -/
theorem exists_isWeilProjection (hJ : J = q.ker) (hq : Continuous q)
    (ho : IsOpenMap q) (hs : Function.Surjective q) :
    ∃ (μJ : Measure J) (_ : μJ.IsHaarMeasure) (_ : μJ.IsMulRightInvariant),
      IsWeilProjection q J μG μD μJ := by
  subst J
  obtain ⟨μJ, hi, hr, ν, hν, hm⟩ := exists_isCompatible_ker_map_eq q μG μD hq ho hs
  let e := leftQuotientKerHomeomorphOfOpenSurjection q hq ho hs
  have he : (e : LeftQuotient q.ker → D) = leftQuotientDescendHom q q.ker le_rfl := by
    funext y
    induction y using Quotient.inductionOn with
    | h g => rfl
  exact ⟨μJ, hi, hr, ν, e, hν, fun _ => rfl, e.continuous.measurable, by rw [he, hm]⟩

variable {q J μG μD} {μJ : Measure J} [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant]

omit [IsTopologicalGroup D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
  [μG.IsMulRightInvariant] [μD.IsHaarMeasure] in
/-- Level volume factors through the kernel and the image. -/
theorem IsWeilProjection.measure_openSubgroup_eq_mul (h : IsWeilProjection q J μG μD μJ)
    (hJ : IsClosed (J : Set G)) (K : OpenSubgroup G) :
    μG (K : Set G) = μJ (K.toSubgroup.subgroupOf J : Set J) *
      μD (K.toSubgroup.map q : Set D) := by
  obtain ⟨ν, e, hν, he, hm⟩ := h
  have him : (K.toSubgroup.map q : Set D) = e '' compactOpenQuotientOrbit J K := by
    rw [compactOpenQuotientOrbit, Set.image_image]
    simp_rw [he]
    rfl
  rw [hν.measure_openSubgroup_eq_mul hJ K, him,
    ← hm.map_eq, (show MeasurableEmbedding e from e.toMeasurableEquiv.measurableEmbedding).map_apply,
    Set.preimage_image_eq _ e.injective]

omit [IsTopologicalGroup D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
  [μG.IsMulRightInvariant] [μD.IsHaarMeasure] in
/-- Measurable left-coset averages computed on the target group. -/
theorem IsWeilProjection.exists_lintegral_left (h : IsWeilProjection q J μG μD μJ)
    (hJ : IsClosed (J : Set G)) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∃ a : D → ℝ≥0∞, Measurable a ∧ (∀ g, a (q g) = ∫⁻ j : J, f (j.val * g) ∂μJ) ∧
      (∫⁻ g, f g ∂μG) = ∫⁻ d, a d ∂μD := by
  obtain ⟨ν, e, hν, he, hm⟩ := h
  have : LocallyCompactSpace J := hJ.locallyCompactSpace
  have : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set G)
  let a := quotientAverageENNReal J μJ f
  have ha : Measurable a := by
    apply (measurable_quotient_iff J hJ _).mpr
    change Measurable (fun g : G => ∫⁻ j : J, f (j.val * g) ∂μJ)
    exact Measurable.lintegral_prod_right (hf.comp (continuous_subtype_val.comp continuous_snd |>.mul continuous_fst).measurable)
  refine ⟨a ∘ e.symm, ha.comp e.symm.continuous.measurable, fun g => ?_, ?_⟩
  · rw [← he, Function.comp_apply, e.symm_apply_apply]
    rfl
  · rw [hν.lintegral_eq_lintegral_quotientAverageENNReal hJ f hf,
        ← hm.map_eq, lintegral_map (ha.comp e.symm.continuous.measurable) hm.measurable]
    simp only [Function.comp_apply, e.symm_apply_apply, a]

/-- Inverting on all three groups gives the corresponding right-coset formula. -/
theorem IsWeilProjection.exists_lintegral_right (h : IsWeilProjection q J μG μD μJ)
    (hJ : IsClosed (J : Set G)) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∃ a : D → ℝ≥0∞, Measurable a ∧ (∀ g, a (q g) = ∫⁻ j : J, f (g * j.val) ∂μJ) ∧
      (∫⁻ g, f g ∂μG) = ∫⁻ d, a d ∂μD := by
  have : LocallyCompactSpace J := hJ.locallyCompactSpace
  have : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set G)
  have := Langlands.isInvInvariant_of_isMulRightInvariant μG
  have := Langlands.isInvInvariant_of_isMulRightInvariant μJ
  obtain ⟨a, ha, he, hi⟩ := h.exists_lintegral_left hJ (hf.comp measurable_inv)
  refine ⟨fun d => a d⁻¹, ha.comp measurable_inv, fun g => ?_, ?_⟩
  · dsimp only
    rw [← map_inv, he]
    simpa only [Function.comp_apply, mul_inv_rev, inv_inv, Subgroup.coe_inv] using
      (lintegral_inv_eq_self (μ := μJ) (fun j : J => f (g * j.val)))
  · rw [lintegral_inv_eq_self]
    simpa only [Function.comp_apply, lintegral_inv_eq_self] using hi

end Langlands.QuotientIntegration
