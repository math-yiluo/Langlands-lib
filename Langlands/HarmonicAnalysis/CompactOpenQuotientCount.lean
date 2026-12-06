import Langlands.HarmonicAnalysis.CompactOpenQuotientCountStatement

/-!
# Haar measure and coset counts
-/

open MeasureTheory
open scoped ENNReal

namespace Langlands.HarmonicAnalysis

variable {U : Type*} [Group U] (J : Subgroup U)

private theorem quotientMk_preimage_singleton (q : U ⧸ J) :
    QuotientGroup.mk ⁻¹' {q} = (fun u : U => q.out⁻¹ * u) ⁻¹' (J : Set U) := by
  ext u
  change (QuotientGroup.mk u : U ⧸ J) = q ↔ q.out⁻¹ * u ∈ J
  rw [eq_comm, ← QuotientGroup.eq, QuotientGroup.out_eq']

private theorem quotientMk_preimage_eq_biUnion (A : Set (U ⧸ J)) :
    QuotientGroup.mk ⁻¹' A = ⋃ q ∈ A, QuotientGroup.mk ⁻¹' {q} := by
  rw [← Set.preimage_iUnion₂, Set.biUnion_of_singleton]

variable [TopologicalSpace U] [IsTopologicalGroup U]

private theorem isCompact_preimage_quotient_of_finite (hJ : IsCompact (J : Set U))
    {A : Set (U ⧸ J)} (hA : A.Finite) : IsCompact (QuotientGroup.mk ⁻¹' A) := by
  rw [quotientMk_preimage_eq_biUnion J A]
  exact hA.isCompact_biUnion fun q _ => by
    rw [quotientMk_preimage_singleton J]
    exact (Homeomorph.mulLeft q.out⁻¹).isCompact_preimage.2 hJ

variable [MeasurableSpace U] [BorelSpace U]

/-- Haar measure of a finite union of left cosets of an open subgroup. -/
theorem measure_preimage_quotient_of_finite (hJ : IsOpen (J : Set U))
    (μ : Measure U) [μ.IsMulLeftInvariant] {A : Set (U ⧸ J)} (hA : A.Finite) :
    μ (QuotientGroup.mk ⁻¹' A) = (A.ncard : ℝ≥0∞) * μ (J : Set U) := by
  classical
  conv_lhs => rw [quotientMk_preimage_eq_biUnion J A, ← hA.coe_toFinset]
  simp only [Finset.mem_coe]
  rw [Set.ncard_eq_toFinset_card A hA,
    measure_biUnion_finset (μ := μ) (s := hA.toFinset)
      (f := fun q => QuotientGroup.mk ⁻¹' {q})]
  · simp only [quotientMk_preimage_singleton J, measure_preimage_mul, Finset.sum_const,
      nsmul_eq_mul]
  · exact Set.pairwiseDisjoint_fiber QuotientGroup.mk _
  · intro q _
    rw [quotientMk_preimage_singleton J]
    exact (hJ.preimage (continuous_const.mul continuous_id)).measurableSet

/-- The Haar scaling of a homeomorphism gives the corresponding coset count. -/
theorem compactOpenQuotientCount (J : Subgroup U) (μ : Measure U) :
    CompactOpenQuotientCountStatement J μ := by
  intro hOpen hCompact hHaar e c hMap A B hA hB
  let : DiscreteTopology (U ⧸ J) := QuotientGroup.discreteTopology hOpen
  have hBCompact : IsCompact (QuotientGroup.mk ⁻¹' B) :=
    hB ▸ e.isCompact_preimage.2 (isCompact_preimage_quotient_of_finite J hCompact hA)
  have hBFinite : B.Finite := by
    have hImage := hBCompact.image (QuotientGroup.continuous_mk (N := J))
    rwa [Set.image_preimage_eq _ QuotientGroup.mk_surjective, isCompact_iff_finite] at hImage
  refine ⟨hBFinite, ?_⟩
  have hMeasurable : MeasurableSet (QuotientGroup.mk ⁻¹' A : Set U) :=
    ((isOpen_discrete A).preimage QuotientGroup.continuous_mk).measurableSet
  have hScaled := congrArg (fun m : Measure U => m (QuotientGroup.mk ⁻¹' A)) hMap
  simp only [Measure.map_apply e.continuous.measurable hMeasurable, Measure.smul_apply,
    smul_eq_mul, hB] at hScaled
  rw [measure_preimage_quotient_of_finite J hOpen μ hA,
    measure_preimage_quotient_of_finite J hOpen μ hBFinite, ← mul_assoc] at hScaled
  exact (ENNReal.mul_left_inj (hOpen.measure_ne_zero μ ⟨1, J.one_mem⟩)
    hCompact.measure_lt_top.ne).mp hScaled

end Langlands.HarmonicAnalysis
