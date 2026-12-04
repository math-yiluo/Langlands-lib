import Langlands.Shimura.Unitary.HarrisUnitaryQuotientPeriodization
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientL2
import Langlands.Analysis.Local.QuotientInvariantComparison
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # The measure of a square-integrable realization of the norm-one quotient -/

noncomputable section

open MeasureTheory Function Set
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator NNReal ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "hU" => isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)

local instance harrisUnitaryQuotientMeasureLocallyCompactSpace :
    LocallyCompactSpace (HarrisUnitaryGroup n I d) := (hU).locallyCompactSpace
local instance harrisUnitaryQuotientMeasureGroupMeasurableSpace :
    MeasurableSpace (HarrisUnitaryGroup n I d) := borel _
local instance harrisUnitaryQuotientMeasureGroupBorelSpace :
    BorelSpace (HarrisUnitaryGroup n I d) := ⟨rfl⟩

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ

local instance harrisUnitaryQuotientMeasureSubgroupMeasurableSpace : MeasurableSpace Δ := borel Δ
local instance harrisUnitaryQuotientMeasureSubgroupBorelSpace : BorelSpace Δ := ⟨rfl⟩
local instance harrisUnitaryQuotientMeasureQuotientMeasurableSpace :
    MeasurableSpace (LeftQuotient Δ) := borel _
local instance harrisUnitaryQuotientMeasureQuotientBorelSpace : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
local instance harrisUnitaryQuotientMeasureSmoothAddCommGroup :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) := Submodule.addCommGroup _

/-- The smooth functions on a compact quotient, as a star subalgebra of the bounded continuous
functions. -/
def harrisUnitarySmoothBounded [CompactSpace Q] : StarSubalgebra ℂ (Q →ᵇ ℂ) where
  carrier := {F | ⇑F ∈ S∞}
  mul_mem' h₁ h₂ := harrisUnitarySmoothQuotient_mul_mem Δ h₁ h₂
  one_mem' := harrisUnitarySmoothQuotient_const_mem Δ 1
  add_mem' h₁ h₂ := (harrisUnitarySmoothQuotient n I d Δ).add_mem h₁ h₂
  zero_mem' := (harrisUnitarySmoothQuotient n I d Δ).zero_mem
  algebraMap_mem' c := harrisUnitarySmoothQuotient_const_mem Δ c
  star_mem' h := harrisUnitarySmoothQuotient_star_mem Δ h

theorem mem_harrisUnitarySmoothBounded [CompactSpace Q] (F : Q →ᵇ ℂ) :
    F ∈ harrisUnitarySmoothBounded Δ ↔ ⇑F ∈ S∞ :=
  Iff.rfl

/-- The smooth bounded functions separate the points of the quotient. -/
theorem harrisUnitarySmoothBounded_separatesPoints [DiscreteTopology Δ] [CompactSpace Q] :
    ((harrisUnitarySmoothBounded Δ).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨F, hF, hne⟩ := exists_harrisUnitarySmoothQuotient_ne Δ hxy
  let B : Q →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨F, continuous_harrisUnitarySmoothQuotient Δ ⟨F, hF⟩⟩
  have hB : B ∈ harrisUnitarySmoothBounded Δ := (mem_harrisUnitarySmoothBounded Δ B).2 hF
  exact ⟨B.toContinuousMap, ⟨B.toContinuousMap, ⟨B, hB, rfl⟩, rfl⟩, hne⟩

/-- In a square-integrable realization, the integral of a smooth function is invariant under
right translation: pair with the class of the constant function `1`, which is fixed by right
translation, and use that the action preserves inner products. -/
theorem integral_harrisUnitarySmoothQuotient_rightTranslate (L : HarrisUnitaryQuotientL2 n I d Δ)
    (F : S∞) (g : G¹) :
    ∫ z, F.val (rightTranslate Δ g z) ∂L.measure = ∫ z, F.val z ∂L.measure := by
  let one : S∞ := ⟨fun _ => 1, harrisUnitarySmoothQuotient_const_mem Δ 1⟩
  have hone : harrisUnitarySmoothRightAction n I d Δ g one = one := rfl
  have key (F : S∞) :
      inner ℂ (L.smoothEmbedding one) (L.smoothEmbedding F) = ∫ z, F.val z ∂L.measure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [L.smoothEmbedding_apply one, L.smoothEmbedding_apply F] with z h1 hF
    rw [h1, hF]
    simp [one]
  have h := L.inner_preserving g (L.smoothEmbedding one) (L.smoothEmbedding F)
  rw [← L.smoothEmbedding_equivariant, ← L.smoothEmbedding_equivariant, hone, key, key] at h
  exact h

/-- The measure of every square-integrable realization of a compact quotient by a discrete
subgroup is invariant under right translation. -/
theorem harrisUnitaryQuotientL2_measurePreserving [DiscreteTopology Δ] [CompactSpace Q]
    (L : HarrisUnitaryQuotientL2 n I d Δ) (g : G¹) :
    MeasurePreserving (rightTranslate Δ g) L.measure L.measure := by
  have := L.finite
  have hm : Measurable (rightTranslate Δ g) := (rightTranslate Δ g).continuous.measurable
  refine ⟨hm, ?_⟩
  have := leftQuotient_t2Space Δ (Subgroup.isClosed_of_discreteTopology (U := Δ))
  have : SecondCountableTopology G¹ := secondCountableTopology_subgroup G¹
  have : SecondCountableTopology Q :=
    TopologicalSpace.Quotient.secondCountableTopology (leftQuotient_isOpenQuotientMap Δ).isOpenMap
  let _ := TopologicalSpace.metrizableSpaceMetric Q
  have : CompleteSpace Q := complete_of_compact
  refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable (𝕜 := ℂ)
    (harrisUnitarySmoothBounded_separatesPoints Δ) ?_
  intro F hF
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  exact integral_harrisUnitarySmoothQuotient_rightTranslate Δ L
    ⟨F, (mem_harrisUnitarySmoothBounded Δ F).1 hF⟩ g

/-- The measure of a square-integrable realization is nonzero. -/
theorem harrisUnitaryQuotientL2_measure_ne_zero (L : HarrisUnitaryQuotientL2 n I d Δ) :
    L.measure ≠ 0 := by
  intro h0
  let one : S∞ := ⟨fun _ => 1, harrisUnitarySmoothQuotient_const_mem Δ 1⟩
  have he : L.smoothEmbedding one = L.smoothEmbedding 0 := by
    have hae : ∀ᵐ _z ∂L.measure, False := by
      rw [h0, ae_zero]
      exact Filter.eventually_bot
    exact Lp.ext (hae.mono fun _ h => h.elim)
  have h1 := congrArg (fun F : S∞ => F.val (leftQuotientMap Δ 1)) (L.smoothEmbedding_injective he)
  simp [one] at h1

/-- **Density of smooth functions**: in a square-integrable realization of a compact quotient by
a discrete subgroup, the classes of smooth functions are dense. By Stone–Weierstrass the smooth
functions are uniformly dense in the continuous functions, which are dense in `L²`. -/
theorem dense_range_harrisUnitaryQuotientL2_smoothEmbedding [DiscreteTopology Δ] [CompactSpace Q]
    (L : HarrisUnitaryQuotientL2 n I d Δ) : Dense (Set.range L.smoothEmbedding) := by
  have := L.finite
  have := leftQuotient_t2Space Δ (Subgroup.isClosed_of_discreteTopology (U := Δ))
  have : SecondCountableTopology G¹ := secondCountableTopology_subgroup G¹
  have : SecondCountableTopology Q :=
    TopologicalSpace.Quotient.secondCountableTopology (leftQuotient_isOpenQuotientMap Δ).isOpenMap
  have : L.measure.Regular := inferInstance
  let A : StarSubalgebra ℂ C(Q, ℂ) :=
    (harrisUnitarySmoothBounded Δ).map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)
  have hA : Dense (A : Set C(Q, ℂ)) := by
    have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
      (harrisUnitarySmoothBounded_separatesPoints Δ)
    rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe, h]
    rfl
  have hd : DenseRange fun c : A =>
      ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) L.measure ℂ (c : C(Q, ℂ)) :=
    (ContinuousMap.toLp_denseRange (p := 2) ℂ L.measure ℂ ENNReal.ofNat_ne_top).comp hA.denseRange_val
      (ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) L.measure ℂ).continuous
  refine Dense.mono ?_ hd
  rintro _ ⟨⟨c, B, hB, rfl⟩, rfl⟩
  refine ⟨⟨⇑B, (mem_harrisUnitarySmoothBounded Δ B).1 hB⟩, Lp.ext ?_⟩
  exact (L.smoothEmbedding_apply _).trans
    (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := L.measure) (𝕜 := ℂ) _).symm

variable [DiscreteTopology Δ]

local instance harrisUnitaryQuotientMeasureCountIsHaarMeasure :
    (Measure.count : Measure Δ).IsHaarMeasure where
  lt_top_of_isCompact _ h := Measure.count_apply_lt_top.mpr h.finite_of_discrete
  open_pos _ _ h := Measure.count_ne_zero h

/-- **The measure of a square-integrable realization is a Haar quotient measure**: it is
compatible (satisfies Weil's integration formula) with a positive multiple of the Haar measure of
the norm-one group and the counting measure of the discrete subgroup. -/
theorem exists_harrisUnitaryQuotientL2_isCompatible [CompactSpace Q]
    (L : HarrisUnitaryQuotientL2 n I d Δ) :
    ∃ c : ℝ≥0, c ≠ 0 ∧
      IsCompatible Δ (c • (Measure.haar : Measure G¹)) Measure.count L.measure := by
  have hΔ : IsClosed (Δ : Set G¹) := Subgroup.isClosed_of_discreteTopology (U := Δ)
  have := L.finite
  have := leftQuotient_t2Space Δ hΔ
  have : SecondCountableTopology G¹ := secondCountableTopology_subgroup G¹
  have : SecondCountableTopology Q :=
    TopologicalSpace.Quotient.secondCountableTopology (leftQuotient_isOpenQuotientMap Δ).isOpenMap
  have : L.measure.Regular := inferInstance
  let L₀ := harrisUnitaryQuotientL2 n I d Δ inferInstance inferInstance
  have h₀ := harrisUnitaryQuotientL2_isCompatible n I d Δ inferInstance inferInstance
  have : L₀.measure.Regular := h₀.regular
  have : (Measure.count : Measure Δ).Regular := inferInstance
  obtain ⟨C, hC, hCν⟩ := exists_pos_smul_eq_of_rightInvariant_quotient Δ hΔ Measure.count
    L.measure L₀.measure (harrisUnitaryQuotientL2_measure_ne_zero Δ L) h₀.nonzero
    (harrisUnitaryQuotientL2_measurePreserving Δ L) h₀.right_invariant
  refine ⟨C.toNNReal, by simpa using hC, ?_⟩
  have hν : L.measure = C.toNNReal • L₀.measure := hCν
  rw [hν]
  exact
    { nonzero := by
        rw [Ne, smul_eq_zero, not_or]
        exact ⟨by simpa using hC, h₀.nonzero⟩
      regular := by
        rw [← hν]
        infer_instance
      right_invariant := fun g => (h₀.right_invariant g).smul_measure _
      averaging_integrable := fun f hf hfc =>
        (h₀.averaging_integrable f hf hfc).smul_measure_nnreal
      integral_formula := fun f hf hfc => by
        rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure,
          h₀.integral_formula f hf hfc] }

end Langlands.Shimura
