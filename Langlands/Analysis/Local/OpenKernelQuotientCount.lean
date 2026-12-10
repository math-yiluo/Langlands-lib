import Langlands.Analysis.Local.OpenHomQuotientFibration

/-! # Counting measure on a discrete kernel quotient -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal

section Rescale

variable {G K : Type*}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (j : K →* G) (hj : IsOpenEmbedding j)
  (μG : Measure G) [IsHaarMeasure μG] (μK : Measure K) [IsHaarMeasure μK]

/-- Rescale ambient Haar measure to restrict to the given Haar measure along an
open embedding. -/
def haarRescaleAtOpenEmbedding : Measure G :=
  let _ := IsHaarMeasure.comap (mH := inferInstance) μG hj
  haarScalarFactor μK (μG.comap j) • μG

omit [T2Space K] in
theorem comap_haarRescaleAtOpenEmbedding :
    (haarRescaleAtOpenEmbedding j hj μG μK).comap j = μK := by
  let _ := IsHaarMeasure.comap (mH := inferInstance) μG hj
  exact (Measure.comap_smul _).trans (isMulLeftInvariant_eq_smul μK (μG.comap j)).symm

instance isHaarMeasure_haarRescaleAtOpenEmbedding :
    IsHaarMeasure (haarRescaleAtOpenEmbedding j hj μG μK) := by
  let _ := IsHaarMeasure.comap (mH := inferInstance) μG hj
  exact IsHaarMeasure.nnreal_smul μG (haarScalarFactor_pos_of_isHaarMeasure μK (μG.comap j)).ne'

instance isMulRightInvariant_haarRescaleAtOpenEmbedding [μG.IsMulRightInvariant] :
    (haarRescaleAtOpenEmbedding j hj μG μK).IsMulRightInvariant := by
  unfold haarRescaleAtOpenEmbedding
  infer_instance

end Rescale

section Count

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group D] [TopologicalSpace D] [DiscreteTopology D] [Countable D]
  [MeasurableSpace D] [BorelSpace D]
  {K : Subgroup G} [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace (LeftQuotient K)] [BorelSpace (LeftQuotient K)]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μK : Measure K} [μK.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μK] [μK.IsOpenPosMeasure]
  {ν : Measure (LeftQuotient K)}

/-- If the kernel is open, restriction fixes the normalization for the
discrete quotient: each target point has mass one in the Weil quotient. -/
theorem IsCompatible.map_leftQuotientDescendHom_eq_count
    (f : G →* D) (hK : K = f.ker) (hf : Continuous f) (hs : Function.Surjective f)
    (hμK : μG.comap (Subtype.val : K → G) = μK) (hν : IsCompatible K μG μK ν) :
    ν.map (leftQuotientDescendHom f K hK.le) = Measure.count := by
  have hKc : IsClosed (K : Set G) := hK ▸ isClosed_singleton.preimage hf
  let _ := leftQuotient_t2Space K hKc
  let q := leftQuotientDescendHom f K hK.le
  have hq : Measurable q := (continuous_leftQuotientDescendHom f K hK.le hf).measurable
  have hqi : Function.Injective q := by
    intro a b hab
    induction a, b using Quotient.inductionOn₂ with
    | h a b =>
      change f a = f b at hab
      apply Quotient.sound
      change QuotientGroup.rightRel K a b
      rw [QuotientGroup.rightRel_apply, hK, MonoidHom.mem_ker, map_mul, map_inv, hab,
        mul_inv_cancel]
  let π := leftQuotientMap K
  have hπ : Measurable π := (leftQuotient_isOpenQuotientMap K).continuous.measurable
  have hπ₁ : π ⁻¹' ({π 1} : Set (LeftQuotient K)) = (K : Set G) := by
    ext g
    change π g = π 1 ↔ g ∈ K
    rw [← hqi.eq_iff]
    change f g = f 1 ↔ g ∈ K
    rw [hK, map_one, MonoidHom.mem_ker]
  obtain ⟨ρ₀, -, hρ₀, -⟩ := exists_continuous_isNormalizingFunction K hKc μK
  let ρ : G → ℝ≥0∞ := fun x => ρ₀ x
  have hρ : IsNormalizingFunction K μK ρ := hρ₀
  have hι : MeasurableEmbedding (Subtype.val : K → G) :=
    hKc.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hμ : μK.map (Subtype.val : K → G) = μG.restrict (K : Set G) := by
    rw [← hμK, hι.map_comap, Subtype.range_coe]
  have h₁ : ν {π 1} = 1 := by
    rw [hν.eq_map_withDensity hKc hρ, Measure.map_apply hπ (measurableSet_singleton _), hπ₁,
      withDensity_apply _ hKc.measurableSet, ← hμ, lintegral_map hρ.measurable hι.measurable]
    simpa only [mul_one] using hρ.lintegral_eq_one (1 : G)
  apply Measure.ext_of_singleton
  intro d
  obtain ⟨g, rfl⟩ := hs d
  have hqg : q ⁻¹' ({f g} : Set D) = {π g} := by
    ext z
    change q z = q (π g) ↔ z = π g
    exact hqi.eq_iff
  rw [Measure.map_apply hq (measurableSet_singleton _), hqg, count_singleton]
  have hi := hν.right_invariant g
  rw [← hi.map_eq, Measure.map_apply hi.measurable (measurableSet_singleton _)]
  have he : rightTranslate K g (π 1) = π g := by
    simp only [π, leftQuotientMap_apply, rightTranslate_mk, one_mul]
  have hpre : (rightTranslate K g) ⁻¹' ({π g} : Set (LeftQuotient K)) = {π 1} := by
    ext z
    change rightTranslate K g z = π g ↔ z = π 1
    rw [← he]
    exact (rightTranslate K g).injective.eq_iff
  rw [hpre, h₁]

end Count

end Langlands.QuotientIntegration
