import Langlands.Representation.Archimedean.CompactPolynomialConcentration
import Langlands.Representation.Archimedean.CompactWeightedTraceApproximation
import Langlands.Representation.RealReductive.FullSliceCompactAverage
import Langlands.Representation.RealReductive.TensoringProjectedTrace
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement

noncomputable section

open Filter Langlands.Analysis.OperatorIdeals Langlands.Archimedean
  Langlands.CompactRepresentativeWeights Langlands.FiniteVectors Langlands.LinearLieGroup
  MeasureTheory
open scoped ContDiff Manifold Matrix Topology

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {χ : R.splitComponent →* ℂˣ}

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Kc" => R.maximalCompact

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞

/-- Average a full slice test with weights in a finite-dimensional subrepresentation,
using the chosen basis to express the weights in coordinates. -/
def fullSliceLeftAverageCoordinates [MeasurableSpace G] [BorelSpace G]
    (ν : Measure Kc) [IsFiniteMeasure ν] (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (f : TestFunction R χ) (S : Subrepresentation (leftRegular (K := Kc)))
    [FiniteDimensional ℂ S.toSubmodule] :
    (Fin (Module.finrank ℂ S.toSubmodule) → ℂ) →ₗ[ℂ] TestFunction R χ :=
  ((R.fullSliceLeftAverage ν h₀ hs f).comp S.toSubmodule.subtype).comp
    (Module.finBasis ℂ S.toSubmodule).equivFun.symm.toLinearMap

private theorem continuous_subMatrix_leftRegular
    (S : Subrepresentation (leftRegular (K := Kc))) [FiniteDimensional ℂ S.toSubmodule] :
    Continuous (KFiniteDual.subMatrix S) := by
  have hS (s : S.toSubmodule) : Continuous (fun k : Kc => S.toRepresentation k s) := by
    have h : Continuous (fun k : Kc => leftRegular k s.val) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        (s.val.continuous.comp (continuous_fst.inv.mul continuous_snd))
    exact h.subtype_mk _
  apply continuous_matrix
  intro i j
  simp only [KFiniteDual.subMatrix_apply, ← Module.Basis.coord_apply]
  exact ((Module.finBasis ℂ S.toSubmodule).coord i).continuous_of_finiteDimensional.comp
    (hS (Module.finBasis ℂ S.toSubmodule j))

set_option backward.isDefEq.respectTransparency false in
/-- A finite weight on the compact group gives a finite-rank averaged test
whose integrated range consists of Harish-Chandra vectors. -/
theorem integratedOperator_range_fullSliceLeftAverage
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (π : HilbertRepresentation.{v, w} G) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (ν : Measure Kc) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (f : TestFunction R χ)
    (a : C(Kc, ℂ)) (ha : a ∈ finiteWeights) :
    FiniteDimensional ℂ (integratedOperator π μ (R.fullSliceLeftAverage ν h₀ hs f a)).toLinearMap.range ∧
      (integratedOperator π μ (R.fullSliceLeftAverage ν h₀ hs f a)).toLinearMap.range ≤
        harishChandraSpace R π.toFrechet := by
  let S := orbitSubrepresentation leftRegular a
  let : FiniteDimensional ℂ S.toSubmodule := (mem_finiteWeights a).mp ha
  let b := Module.finBasis ℂ S.toSubmodule
  let L := fullSliceLeftAverageCoordinates ν h₀ hs f S
  let s : S.toSubmodule := ⟨a, self_mem_orbitSpan leftRegular a⟩
  let u := b.equivFun s
  have hL (k : Kc) (x : Fin (Module.finrank ℂ S.toSubmodule) → ℂ) (g : R.zeroGroup) :
      (L (KFiniteDual.subMatrix S k *ᵥ x)).val g = (L x).val ((k : G)⁻¹ * g) := by
    have h := KFiniteDual.subMatrix_mulVec S k (b.equivFun.symm x)
    change KFiniteDual.subMatrix S k *ᵥ b.equivFun (b.equivFun.symm x) =
      b.equivFun (S.toRepresentation k (b.equivFun.symm x)) at h
    rw [b.equivFun.apply_symm_apply] at h
    rw [h]
    change (R.fullSliceLeftAverage ν h₀ hs f
      (b.equivFun.symm (b.equivFun (S.toRepresentation k (b.equivFun.symm x)))).val).val g =
        (R.fullSliceLeftAverage ν h₀ hs f (b.equivFun.symm x).val).val ((k : G)⁻¹ * g)
    rw [b.equivFun.symm_apply_apply]
    exact R.fullSliceLeftAverage_leftRegular ν h₀ hs f (b.equivFun.symm x).val k g
  have he : L u = R.fullSliceLeftAverage ν h₀ hs f a := by
    change R.fullSliceLeftAverage ν h₀ hs f (b.equivFun.symm (b.equivFun s)).val = _
    rw [b.equivFun.symm_apply_apply]
  have hcont := continuous_subMatrix_leftRegular (R := R) S
  rw [← he]
  exact integratedOperator_range_of_leftType π μ (KFiniteDual.subMatrix S) L hL hcont hadm u

/-- Approximate the identity by finite weights on the maximal compact subgroup. -/
theorem exists_finiteWeights_chartTail [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure Kc) [ν.IsHaarMeasure]
    [IsProbabilityMeasure ν] :
    ∃ (a : ℕ → C(Kc, ℂ)) (r D : ℝ), HasUnitMassChartTail I ν a r D ∧
      ∀ n, a n ∈ finiteWeights := by
  obtain ⟨r, weight, _, hw, hprob, htail⟩ := exists_normalizedEvenPower_chartTail I Kc ν
  let a (n : ℕ) := normalizedEvenPower ν weight ((n + 1) ^ 5)
  obtain ⟨D, hD, hbound⟩ := htail 1
  have ha : HasUnitMassChartTail I ν a r D :=
    ⟨hD.le, fun n => (hprob _).1, fun n => (hprob _).2,
      fun n k hk => by simpa only [pow_one] using hbound n k hk⟩
  have hfinite (n : ℕ) : a n ∈ finiteWeights :=
    (mem_finiteWeights _).mpr (((mem_finiteWeights _).mp
      (pow_mem hw (2 * ((n + 1) ^ 5)))).smul _)
  exact ⟨a, r, D, ha, hfinite⟩

set_option backward.isDefEq.respectTransparency false in
/-- On a full slice the central derivative of the integrated operator is
scalar whenever the Harish-Chandra module has the specified character. -/
theorem integratedOperator_fullSliceEnvelopingTest_eq_smul
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (π : HilbertRepresentation.{v, w} G) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (ξ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hξ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) ξ)
    (z : R.envelopingCenter) (f : TestFunction R χ) :
    integratedOperator π μ (R.fullSliceEnvelopingTest h₀ hs z.val f) =
      ξ z • integratedOperator π μ f := by
  let : T2Space G := R.isEmbedding.t2Space
  let ν : Measure Kc := Measure.haarMeasure ⊤
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure ν := ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Kc))⟩
  obtain ⟨a, _, _, ha, hfinite⟩ := exists_finiteWeights_chartTail (R := R) ν
  let q := R.fullSliceEnvelopingTest h₀ hs z.val f
  ext x
  have hlim (p : TestFunction R χ) :
      Tendsto (fun n => integratedOperator π μ (R.fullSliceLeftAverage ν h₀ hs p (a n)) x)
        atTop (𝓝 (integratedOperator π μ p x)) := by
    simp_rw [R.integratedOperator_fullSliceLeftAverage ν π μ h₀ hs p]
    simpa only [ContinuousLinearMap.comp_apply, compactWeightedOrbit_apply, ContinuousMap.coe_mk,
      map_one, one_apply_eq_self] using tendsto_integral_smul_of_chartTail I ν
        (fun g => π.action g (integratedOperator π μ p x))
        (π.continuous_action.comp (continuous_id.prodMk continuous_const)) a ha
  refine tendsto_nhds_unique ((hlim q).congr ?_) ((hlim f).const_smul (ξ z))
  intro n
  let t := R.fullSliceLeftAverage ν h₀ hs f (a n)
  have hy : integratedOperator π μ t x ∈ harishChandraSpace R π.toFrechet :=
    (integratedOperator_range_fullSliceLeftAverage π μ ν h₀ hs hadm f (a n) (hfinite n)).2 ⟨x, rfl⟩
  change integratedOperator π μ (R.fullSliceLeftAverage ν h₀ hs q (a n)) x = ξ z • integratedOperator π μ t x
  unfold q
  rw [← R.fullSliceEnvelopingTest_leftAverage ν hR h₀ hs z f (a n),
    R.integratedOperator_envelopingTest_apply_of_fullSlice π μ h₀ hs z.val t x ⟨_, hy⟩ rfl,
    hξ z, Module.algebraMap_end_apply]
  rfl

namespace TensoringCharacterProjector

set_option backward.isDefEq.respectTransparency false in
/-- Averaging with a finite weight gives equal traces on the image and on the
tensor product with its test differentiated by the central projector. -/
theorem operatorTrace_fullSliceLeftAverage
    {δ π F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {ρδ : Representation ℂ Kc (harishChandraSpace R δ.toFrechet)}
    {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet)}
    {ζ : R.envelopingCenter →ₐ[ℂ] ℂ} {J : Type i} {ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ}
    (p : TensoringCharacterProjector (R := R) (π := π) (F := F) ρδ dδ ζ ψ)
    (ν : Measure Kc) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ) (f : TestFunction R χ)
    (a : C(Kc, ℂ)) (ha : a ∈ finiteWeights) :
    operatorTrace (integratedOperator δ μ (R.fullSliceLeftAverage ν h₀ hs f a)) =
      operatorTrace (integratedOperator (F.tensorFiniteDimensional π) μ
        (R.fullSliceEnvelopingTest h₀ hs p.centerElement.val (R.fullSliceLeftAverage ν h₀ hs f a))) := by
  obtain ⟨hfin, hδrange⟩ :=
    integratedOperator_range_fullSliceLeftAverage δ μ ν h₀ hs p.admissible_image f a ha
  have hTrange := (integratedOperator_range_fullSliceLeftAverage (F.tensorFiniteDimensional π)
    μ ν h₀ hs p.admissible_tensor f a ha).2
  exact (p.operatorTrace_fullSliceEnvelopingTest hR h₀ hs hδ _ hδrange hTrange hfin).symm

set_option backward.isDefEq.respectTransparency false in
/-- The image's integrated test and the tensor's integrated central derivative
have equal traces when both operators are trace class. -/
theorem operatorTrace_eq_of_traceClass
    {δ π F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {ρδ : Representation ℂ Kc (harishChandraSpace R δ.toFrechet)}
    {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet)}
    {ζ : R.envelopingCenter →ₐ[ℂ] ℂ} {J : Type i} {ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ}
    (p : TensoringCharacterProjector (R := R) (π := π) (F := F) ρδ dδ ζ ψ)
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ)
    (f : TestFunction R χ) (hf : IsTraceClass (integratedOperator δ μ f))
    (hq : IsTraceClass (integratedOperator (F.tensorFiniteDimensional π) μ
      (R.fullSliceEnvelopingTest h₀ hs p.centerElement.val f))) :
    operatorTrace (integratedOperator δ μ f) =
      operatorTrace (integratedOperator (F.tensorFiniteDimensional π) μ
        (R.fullSliceEnvelopingTest h₀ hs p.centerElement.val f)) := by
  let : T2Space G := R.isEmbedding.t2Space
  let ν : Measure Kc := Measure.haarMeasure ⊤
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure ν := ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Kc))⟩
  obtain ⟨a, _, _, ha, hfinite⟩ := exists_finiteWeights_chartTail (R := R) ν
  let q := R.fullSliceEnvelopingTest h₀ hs p.centerElement.val f
  let tensor := F.tensorFiniteDimensional π
  have hδlim := operatorTrace_compactWeightedOrbit_tendsto I ν δ.action δ.continuous_action
    a ha _ hf
  have hTlim := operatorTrace_compactWeightedOrbit_tendsto I ν tensor.action tensor.continuous_action
    a ha _ hq
  have hEq (n : ℕ) :
      operatorTrace ((compactWeightedOrbit ν δ.action δ.continuous_action
        ⟨Subtype.val, continuous_subtype_val⟩ (a n)).comp (integratedOperator δ μ f)) =
      operatorTrace ((compactWeightedOrbit ν tensor.action tensor.continuous_action
        ⟨Subtype.val, continuous_subtype_val⟩ (a n)).comp (integratedOperator tensor μ q)) := by
    rw [← R.integratedOperator_fullSliceLeftAverage ν δ μ h₀ hs f (a n),
      ← R.integratedOperator_fullSliceLeftAverage ν tensor μ h₀ hs q (a n)]
    rw [show R.fullSliceLeftAverage ν h₀ hs q (a n) =
      R.fullSliceEnvelopingTest h₀ hs p.centerElement.val
        (R.fullSliceLeftAverage ν h₀ hs f (a n)) from
      (R.fullSliceEnvelopingTest_leftAverage ν hR h₀ hs p.centerElement f (a n)).symm]
    exact p.operatorTrace_fullSliceLeftAverage ν hR h₀ hs hδ f (a n) (hfinite n)
  exact tendsto_nhds_unique (hδlim.congr hEq) hTlim

set_option backward.isDefEq.respectTransparency false in
/-- For a regular tensor character the image's trace is its pairing with the
central derivative of the test. -/
theorem hasTraceOn_of_traceClass
    {δ π F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {ρδ : Representation ℂ Kc (harishChandraSpace R δ.toFrechet)}
    {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet)}
    {ζ : R.envelopingCenter →ₐ[ℂ] ℂ} {J : Type i} {ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ}
    (p : TensoringCharacterProjector (R := R) (π := π) (F := F) ρδ dδ ζ ψ)
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (f : TestFunction R χ) (hf : IsTraceClass (integratedOperator δ μ f)) :
    HasTraceOn δ.action R.zeroGroup μ f.val
      (∫ g : R.zeroGroup, (R.fullSliceEnvelopingTest h₀ hs p.centerElement.val f).val g *
        (Θ g * Matrix.trace (F.finiteDimensionalMatrix (g : G))) ∂μ) := by
  let q := R.fullSliceEnvelopingTest h₀ hs p.centerElement.val f
  let tensor := F.tensorFiniteDimensional π
  have hΘT := R.isRegularCharacterFunction_tensorFiniteDimensional F h₀ hs hΘ
  have hq := (hasTraceOn_iff_integratedOperator tensor μ q _).mp (hΘT.2.2 q.val q.property)
  have ht := p.operatorTrace_eq_of_traceClass hR h₀ hs hδ f hf hq.1
  exact (hasTraceOn_iff_integratedOperator δ μ f _).mpr ⟨hf, ht.trans hq.2⟩

end TensoringCharacterProjector

end Langlands.RealReductive
