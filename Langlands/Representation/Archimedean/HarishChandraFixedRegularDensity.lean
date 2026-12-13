import Langlands.Representation.Archimedean.HarishChandraExponentialSliceFactorUniqueness
import Langlands.Representation.Archimedean.HarishChandraWeightedSliceRepresentative
import Langlands.Representation.Archimedean.RealAdjointDominatedExtension

/-! # Extension of regular densities in the inherited fixed slice norm -/

open Filter MeasureTheory Set
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Function LieAlgebra Module Polynomial TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
open private isCompl_adjoint_fixed from Langlands.Representation.Archimedean.HarishChandraFixedSliceForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "F(" a ")" => realAdjointFixedSubalgebra I a
local notation "Based(" a ")" => FixedLieAlgebraWithBasisNorm I a
private abbrev densityFixedModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => densityFixedModule I a
local notation "D(" a ")" => conjugationDifference I a
local notation "Orbit(" a ")" => LinearMap.range (D(a))

variable {a : G}

open private restrictOpen_quadraticEigen from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceFactorUniqueness

local notation "Reg(" a ")" => realAdjointRegularSet (F(a))

/-- The normalized size of a function on a fixed slice is locally bounded
at every point of the open domain, when evaluated at regular points. -/
def HasBoundedFixedSliceNormalization (a : G) (U : Opens Fixed(a)) (v : Fixed(a) → ℂ) : Prop :=
  ∀ x ∈ U, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, y ∈ Reg(a) →
    ‖v y‖ * Real.sqrt (realAdjointDiscriminant (L := F(a)) y) ≤ C

variable [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 2400000 in
/-- Transport the Lie algebra extension theorem using the pushforward of the
given additive Haar measure under the change of norm. -/
theorem IsExponentialSliceQuadraticEigenDistribution.fixedSliceDensity
    [I.Boundaryless] (hclass : IsHarishChandraClass (G := G) I)
    {ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))}
    {U : Opens Fixed(a)} {T : 𝓓'(U, ℂ)} {eigenvalue : ℂ}
    (hT : IsExponentialSliceQuadraticEigenDistribution I hclass a ha T eigenvalue)
    (μ : Measure Fixed(a)) [μ.IsAddHaarMeasure] {v : Fixed(a) → ℂ}
    (hm : Measurable v) (hz : ∀ y ∉ Reg(a), v y = 0)
    (hb : HasBoundedFixedSliceNormalization I a U v)
    (hreg : ∀ f : 𝓓(U, ℝ), tsupport (f : Fixed(a) → ℝ) ⊆ Reg(a) →
      T f = ∫ y, (f y : ℂ) * v y ∂μ) : IsLocallyIntegrableRealTestDensity μ T U v := by
  let e := fixedLieAlgebraNormChart I U
  let J := fixedLieAlgebraNormTestEquiv I U
  let S := fixedSliceDistributionInBasisNorm I T
  let B : LinearMap.BilinForm ℝ (F(a)) := harishChandraFixedInvariantForm I hclass a
  let hB := harishChandraFixedInvariantForm_nondegenerate I hclass a ha
  let b := finBasis ℝ (F(a))
  have hr : radical ℝ (F(a)) = center ℝ (F(a)) := by
    let : IsKilling ℝ (𝔤 ⧸ center ℝ 𝔤) := isKilling_centerQuotient hclass.1
    exact (hasCentralRadical_iff ℝ (F(a))).mp
      (hasCentralRadical_lieEquivFixedSubalgebra (groupTangentConjugationLieEquiv I a)
        (isCompl_adjoint_fixed I a ha))
  have hI : B.lieInvariant (F(a)) := by
    intro x y z
    rw [← lie_skew, map_neg, LinearMap.neg_apply, harishChandraFixedInvariantForm_apply_lie I hclass a]
  have hS : B.IsSymm := harishChandraFixedInvariantForm_isSymm I hclass a
  let regular : Set Based(a) := realAdjointRegularSet (F(a))
  let adjoint (x : F(a)) : Based(a) →L[ℝ] Based(a) := continuousRealLieAdjoint (L := F(a)) x
  have hSI : IsInvariantUnderLinearFields adjoint S := by
    intro x
    apply DFunLike.ext
    intro f
    let A : Based(a) →L[ℝ] Based(a) := continuousRealLieAdjoint (L := F(a)) x
    let K := exponentialSliceFixedAdjointField I a ha x
    change T (J (vectorFieldDivergenceTest A.contDiff.contDiffOn f)) = 0
    exact (congrArg (fun g : 𝓓(U, ℝ) => T g)
      (fixedLieAlgebraNormTestEquiv_adjointDivergenceTest I ha U x f)).trans
      (DFunLike.congr_fun (hT.1 x) (J f))
  have hEig : bilinFormLaplacianDistributionAction (E := Based(a)) B hB b S = eigenvalue • S := by
    apply DFunLike.ext
    intro f
    change T (J (bilinFormLaplacianTestCLM (E := Based(a)) B hB b f)) = eigenvalue * T (J f)
    exact (congrArg (fun g : 𝓓(U, ℝ) => T g)
      (fixedLieAlgebraNormTestEquiv_bilinFormLaplacianTestCLM I B hB b U f)).trans
      (DFunLike.congr_fun hT.2 (J f))
  let : MeasurableSpace Based(a) := borel Based(a)
  let : BorelSpace Based(a) := ⟨rfl⟩
  let : MeasurableSpace (F(a)) := borel Based(a)
  let : TopologicalSpace (F(a)) := inferInstanceAs (TopologicalSpace Based(a))
  let : BorelSpace (F(a)) := ⟨rfl⟩
  let j := fixedLieAlgebraNormEquiv I a
  let ν := μ.map j.symm
  have : ν.IsAddHaarMeasure := j.symm.isAddHaarMeasure_map μ
  have hj : MeasurableEmbedding j.symm := j.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  let w : Based(a) → ℂ := v ∘ j
  have he (f : 𝓓(chartTarget e, ℝ)) :
      (∫ y, (f y : ℂ) * w y ∂ν) = ∫ x, (J f x : ℂ) * v x ∂μ := by
    rw [show ν = μ.map j.symm from rfl, hj.integral_map]
    apply integral_congr_ae
    filter_upwards with x
    rw [show J f x = f (j.symm x) from fixedLieAlgebraNormTestEquiv_apply I U f x]
    simp only [w, comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  let V : Opens Based(a) := chartTarget e
  have hbounded : HasLocallyBoundedAdjointNormalization (L := F(a)) V w := by
    intro x hx
    obtain ⟨C, hC⟩ := hb (j x) hx
    exact ⟨C, (j.continuous.tendsto x).eventually hC⟩
  have hrep : IsLocallyIntegrableRealTestDensity ν S (chartTarget e) w := by
    apply isLocallyIntegrableRealTestDensity_of_quadraticEigen (L := F(a)) hr ν B hI hB hS
      hSI hEig (hm.comp j.continuous.measurable) (fun y hy => hz (j y) hy) hbounded
    intro f hf
    refine Eq.trans ?_ (he f).symm
    apply hreg (J f)
    intro x hx
    have hsupport := tsupport_pullbackChartTestCLM_subset e
      (fixedLieAlgebraNormEquiv I a).symm.contDiff.contDiffOn f
    obtain ⟨y, hy, rfl⟩ := hsupport hx
    exact hf hy
  refine ⟨hm, ?_, ?_⟩
  · intro x hx
    have hi := hrep.2.1 (j.symm x) (e.map_source hx)
    rw [(chartTarget e).isOpen.nhdsWithin_eq (show j.symm x ∈ chartTarget e from e.map_source hx)] at hi
    rw [U.isOpen.nhdsWithin_eq hx]
    have heq : v = w ∘ j.symm := by ext y; simp [w]
    rw [heq, ← hj.integrableAtFilter_map_iff, j.symm.map_nhds_eq]
    exact hi
  · intro f _
    obtain ⟨g, rfl⟩ := J.surjective f
    exact (hrep.2.2 g g.tsupport_subset).trans (he g)

set_option maxHeartbeats 850000 in
/-- For local representation at zero a bound and the regular test formula on
possibly different neighborhoods of zero suffice. -/
theorem IsExponentialSliceQuadraticEigenDistribution.fixedSliceDensityNear
    [I.Boundaryless] (hclass : IsHarishChandraClass (G := G) I)
    {ha : IsCompl Orbit(a) (LinearMap.ker (D(a)))}
    {U : Opens Fixed(a)} {T : 𝓓'(U, ℂ)} {eigenvalue : ℂ}
    (hT : IsExponentialSliceQuadraticEigenDistribution I hclass a ha T eigenvalue)
    (μ : Measure Fixed(a)) [μ.IsAddHaarMeasure] {v : Fixed(a) → ℂ}
    (hm : Measurable v) (hz : ∀ y ∉ Reg(a), v y = 0)
    (hb : ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : Fixed(a)), y ∈ Reg(a) →
      ‖v y‖ * Real.sqrt (realAdjointDiscriminant (L := F(a)) y) ≤ C)
    (hU : (0 : Fixed(a)) ∈ U) {s : Set Fixed(a)} (hs : s ∈ 𝓝 (0 : Fixed(a)))
    (hreg : ∀ f : 𝓓(U, ℝ), tsupport (f : Fixed(a) → ℝ) ⊆ s ∩ Reg(a) →
      T f = ∫ y, (f y : ℂ) * v y ∂μ) : HasLocallyIntegrableRealTestDensityNear μ T 0 := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨t, ht, hto, ht₀⟩ := mem_nhds_iff.mp
    (inter_mem (U.isOpen.mem_nhds hU) (inter_mem hs hC))
  let V : Opens Fixed(a) := ⟨t, hto⟩
  have hVU : V ≤ U := fun _ h => (ht h).1
  have hR := restrictOpen_quadraticEigen I hclass a hVU hT
  have hB : HasBoundedFixedSliceNormalization I a V v := by
    intro x hx
    exact ⟨C, mem_of_superset (hto.mem_nhds hx) fun _ hy => (ht hy).2.2⟩
  have hrep := hR.fixedSliceDensity I hclass μ hm hz hB (by
    intro f hf
    change T (TestFunction.monoCLM ℝ f) = _
    have he : ((TestFunction.monoCLM ℝ f : 𝓓(U, ℝ)) : Fixed(a) → ℝ) = f := by simp [hVU]
    rw [hreg _ (by rw [he]; exact fun y hy => ⟨(ht (f.tsupport_subset hy)).2.1, hf hy⟩), he])
  refine ⟨V, hVU, ht₀, v, hm, hrep.2.1, ?_⟩
  intro f hf
  let g : 𝓓(V, ℝ) := ⟨f, f.contDiff, f.hasCompactSupport, hf⟩
  have he : (TestFunction.monoCLM ℝ g : 𝓓(U, ℝ)) = f := by ext x; simp [hVU, g]
  have h := hrep.2.2 g hf
  change T (TestFunction.monoCLM ℝ g) = _ at h
  rw [he] at h
  exact h

end Langlands.Archimedean
