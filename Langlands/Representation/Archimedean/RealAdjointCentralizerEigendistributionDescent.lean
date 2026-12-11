import Langlands.Representation.Archimedean.RealAdjointCentralizerSliceWeightInvariance
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # Local descent of the quadratic eigenvalue equation to a real adjoint slice -/

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

section Restriction

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype ι] [DecidableEq ι] {A A₀ : Opens X}

/-- The quadratic eigendistribution equation on an open test domain. -/
def IsBilinFormLaplacianEigendistribution (B : LinearMap.BilinForm ℝ X) (hB : B.Nondegenerate)
    (b : Basis ι ℝ X) (D : 𝓓'(A, ℂ)) (eigenvalue : ℂ) : Prop :=
  D.comp (bilinFormLaplacianTestCLM B hB b) = eigenvalue • D

omit [FiniteDimensional ℝ X] [Fintype ι] [DecidableEq ι] in
private theorem monoCLM_coe_test (hA₀ : A₀ ≤ A) (f : 𝓓(A₀, ℝ)) :
    ((TestFunction.monoCLM ℝ f : 𝓓(A, ℝ)) : X → ℝ) = f := by
  simp [hA₀]

omit [FiniteDimensional ℝ X] in
private theorem isBilinFormLaplacianEigendistribution_restrict (hA₀ : A₀ ≤ A)
    (B : LinearMap.BilinForm ℝ X) (hB : B.Nondegenerate) (b : Basis ι ℝ X)
    {D : 𝓓'(A, ℂ)} {eigenvalue : ℂ}
    (hD : IsBilinFormLaplacianEigendistribution B hB b D eigenvalue) :
    IsBilinFormLaplacianEigendistribution B hB b (restrictOpenDistribution hA₀ D) eigenvalue := by
  apply DFunLike.ext
  intro f
  let j : 𝓓(A₀, ℝ) →L[ℝ] 𝓓(A, ℝ) := TestFunction.monoCLM ℝ
  have hj : j (bilinFormLaplacianTestCLM B hB b f) = bilinFormLaplacianTestCLM B hB b (j f) := by
    ext x
    rw [congrFun (monoCLM_coe_test hA₀ _) x, bilinFormLaplacianTestCLM_apply,
      bilinFormLaplacianTestCLM_apply, monoCLM_coe_test hA₀ f]
  change D (j (bilinFormLaplacianTestCLM B hB b f)) = eigenvalue • D (j f)
  rw [hj]
  exact DFunLike.congr_fun hD (j f)

omit [Fintype ι] [DecidableEq ι] in
private theorem isInvariantUnderLinearFields_restrictOpen (hA₀ : A₀ ≤ A)
    {Y : Type*} {ρ : Y → X →L[ℝ] X} {D : 𝓓'(A, ℂ)}
    (hD : IsInvariantUnderLinearFields ρ D) :
    IsInvariantUnderLinearFields ρ (restrictOpenDistribution hA₀ D) := by
  intro y
  apply DFunLike.ext
  intro f
  let j : 𝓓(A₀, ℝ) →L[ℝ] 𝓓(A, ℝ) := TestFunction.monoCLM ℝ
  let hρ₀ : ContDiffOn ℝ ∞ (ρ y) A₀ := (ρ y).contDiff.contDiffOn
  let hρ : ContDiffOn ℝ ∞ (ρ y) A := (ρ y).contDiff.contDiffOn
  have hj : j (vectorFieldDivergenceTest hρ₀ f) = vectorFieldDivergenceTest hρ (j f) := by
    ext x
    rw [congrFun (monoCLM_coe_test hA₀ _) x, vectorFieldDivergenceTest_apply,
      vectorFieldDivergenceTest_apply, monoCLM_coe_test hA₀ f]
  change D (j (vectorFieldDivergenceTest hρ₀ f)) = 0
  rw [hj]
  exact DFunLike.congr_fun (hD y) (j f)

omit [FiniteDimensional ℝ X] [Fintype ι] [DecidableEq ι] in
private theorem jacobianNormalizedOpenChartDistribution_restrictTarget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : OpenPartialHomeomorph E X} {U : Opens E}
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (M : E ≃L[ℝ] X) (hU : U ≤ chartSource e) (hA : e.target ⊆ A)
    (D : 𝓓'(A, ℂ)) :
    jacobianNormalizedOpenChartDistribution he hi M hU Subset.rfl
      (restrictOpenDistribution (Ω' := chartTarget e) hA D) =
        jacobianNormalizedOpenChartDistribution he hi M hU hA D := by
  apply DFunLike.ext
  intro f
  apply congrArg D
  ext x
  change (TestFunction.monoCLM ℝ
    (jacobianNormalizedOpenChartTestCLM he hi M hU (A := chartTarget e) Subset.rfl f) :
      𝓓(A, ℝ)) x = jacobianNormalizedOpenChartTestCLM he hi M hU hA f x
  rw [congrFun (monoCLM_coe_test (A₀ := chartTarget e) hA _) x,
    congrFun (coe_jacobianNormalizedOpenChartTestCLM he hi M hU (A := chartTarget e) Subset.rfl f) x,
    congrFun (coe_jacobianNormalizedOpenChartTestCLM he hi M hU hA f) x]

end Restriction

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}

local notation "P" => LinearMap.range (LieAlgebra.ad ℝ L s)
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

section LocalDescent

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "O" => Fin d → ℝ
local notation "ChartSpace" => O × Z

set_option maxHeartbeats 850000 in
private theorem radialTest_eigen_of_chartFactor
    {e : OpenPartialHomeomorph ChartSpace L} {b : Fin d → L} {Q : Opens O} {V : Opens Z}
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hf : EqOn e (realAdjointAffineSlice b s (realAdjointCentralizerInclusion s)) e.source)
    (M : ChartSpace ≃L[ℝ] L) (hU : productTestDomain Q V ≤ chartSource e)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (hx : ∀ p ∈ e.source, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + p.2)))
    (hxV : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L)
    (hnd : B.Nondegenerate) (hSymm : B.IsSymm) (bL : Basis ι ℝ L) (bP : Basis κ ℝ P)
    {T : 𝓓'(chartTarget e, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    {eigenvalue : ℂ} (hTE : IsBilinFormLaplacianEigendistribution B hnd bL T eigenvalue)
    (S : 𝓓'(V, ℂ))
    (hS : ∀ f, jacobianNormalizedOpenChartDistribution he hi M hU Subset.rfl T
      (realAdjointSliceTestSwap Q V f) = S (productFiberIntegralTest volume f))
    (χ : 𝓓(Q, ℝ)) (hχ : (∫ q, χ q) = 1) :
    S.comp (realAdjointCentralizerRadialTestCLM hs hxV B hB hnd hSymm
      (Module.finBasis ℝ Z) bP) = eigenvalue • S := by
  apply DFunLike.ext
  intro f
  let g := productKernelTestCLM (U := V)
    (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ) f
  let j := jacobianNormalizedOpenChartTestCLM he hi M hU (A := chartTarget e) Subset.rfl
  have hg : productFiberIntegralTest volume g = f := by
    ext z
    change (∫ q, χ q * f z) = f z
    rw [integral_mul_const, hχ, one_mul]
  have hR : T (j (realAdjointSliceProductTest χ f)) = S f := (hS g).trans (congrArg S hg)
  have h := eval_realAdjointCentralizerSliceFactor_radialTest he hi hf M hU hs hx hxV
    B hB hnd hSymm bL (Module.finBasis ℝ Z) bP hT S hS χ hχ f
  change S (realAdjointCentralizerRadialTestCLM hs hxV B hB hnd hSymm
    (Module.finBasis ℝ Z) bP f) = eigenvalue • S f
  rw [← h]
  exact (DFunLike.congr_fun hTE (j (realAdjointSliceProductTest χ f))).trans
    (congrArg (fun z : ℂ ↦ eigenvalue • z) hR)

end LocalDescent

section Existence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "d" => Module.finrank ℝ P
local notation "O" => Fin d → ℝ
local notation "ChartSpace" => O × Z

set_option maxHeartbeats 1800000 in
/-- At an affine centralizer point with invertible transverse action, the
normalized chart of an invariant quadratic eigendistribution factors through
orbit integration. The square-root weighted factor satisfies the centralizer
eigenvalue equation with the weight potential subtracted. -/
theorem exists_realAdjointCentralizerWeightedEigendistributionSlice
    {A : Opens L} {T : 𝓓'(A, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L)
    (hnd : B.Nondegenerate) (hSymm : B.IsSymm) (bL : Basis ι ℝ L)
    {eigenvalue : ℂ} (hTE : IsBilinFormLaplacianEigendistribution B hnd bL T eigenvalue)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) (z : Z)
    (hz : IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (hAz : s + realAdjointCentralizerInclusion s z ∈ A) :
    ∃ (e : OpenPartialHomeomorph ChartSpace L) (V : Opens Z) (r : ℝ)
      (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
      (hA : e.target ⊆ A)
      (hQV : productTestDomain (openIntervalBox d (-r) r) V ≤ chartSource e)
      (hxV : ∀ w ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + w)))
      (S : 𝓓'(V, ℂ)),
      0 < r ∧ z ∈ V ∧
      EqOn e (realAdjointAffineSlice (realAdjointCentralizerDirections s) s
        (realAdjointCentralizerInclusion s)) e.source ∧
      (∀ f, jacobianNormalizedOpenChartDistribution he hi
        (realAdjointCentralizerSliceEquiv s hs z hz) hQV hA T
        (realAdjointSliceTestSwap (openIntervalBox d (-r) r) V f) =
          S (productFiberIntegralTest volume f)) ∧
      IsInvariantUnderLinearFields continuousRealLieAdjoint
        (realAdjointCentralizerWeightedSliceDistribution hxV S) ∧
      let BZ := B.restrict (Z).toSubmodule
      let hZ := nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs
      let hδ := contDiffOn_realAdjointCentralizerSliceWeight hxV
      let hQ := contDiffOn_bilinFormLaplacianWeightPotential (E := Z) BZ hZ hδ
        (fun w hw ↦ (realAdjointCentralizerSliceWeight_pos (hxV w hw)).ne')
      (realAdjointCentralizerWeightedSliceDistribution hxV S).comp
          (bilinFormLaplacianTestCLM (E := Z) BZ hZ (Module.finBasis ℝ Z) -
            localScalarMultiplierCLM hQ) =
        eigenvalue • realAdjointCentralizerWeightedSliceDistribution hxV S := by
  classical
  let b := realAdjointCentralizerDirections s
  let j := realAdjointCentralizerInclusion s
  let M := realAdjointCentralizerSliceEquiv s hs z hz
  obtain ⟨e₀, he₀z, hA₀, hf₀, he₀, hi₀⟩ := exists_realAdjointAffineSlice_chart b s j z M
    A.isOpen hAz (realAdjointCentralizerSliceEquiv_apply s hs z hz)
  let U := {p : ChartSpace | adjointTransverseDeterminant s (⟨s, lie_self s⟩ + p.2) ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne_fun ((contDiff_adjointTransverseDeterminant s).continuous.comp
      (continuous_const.add continuous_snd)) continuous_const
  let e := e₀.restrOpen U hU
  have hez : (0, z) ∈ e.source := ⟨he₀z, adjointTransverseDeterminant_ne_zero_of_isUnit hz⟩
  have he : ContDiffOn ℝ ∞ e e.source := he₀.mono inter_subset_left
  have hi : ContDiffOn ℝ ∞ e.symm e.target := hi₀.mono inter_subset_left
  have hf : EqOn e (realAdjointAffineSlice b s j) e.source := hf₀.mono inter_subset_left
  have hA : e.target ⊆ A := inter_subset_left.trans hA₀
  have hx (p : ChartSpace) (hp : p ∈ e.source) :
      IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + p.2)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp.2)
  obtain ⟨U₀, V₀, hU₀, hU₀zero, hV₀, hV₀z, hprod⟩ :=
    mem_nhds_prod_iff'.mp (e.open_source.mem_nhds hez)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU₀.mem_nhds hU₀zero)
  let Q := openIntervalBox d (-r) r
  let V : Opens Z := ⟨V₀, hV₀⟩
  have hQV : productTestDomain Q V ≤ chartSource e := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_productTestDomain.mp hp
    refine hprod ⟨hball ?_, hp₂⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i
    exact abs_lt.mpr (mem_openIntervalBox.mp hp₁ i)
  have hzeroQ : (0 : O) ∈ Q := mem_openIntervalBox.mpr fun _ ↦ ⟨neg_neg_of_pos hr, hr⟩
  have hxV (w : Z) (hw : w ∈ V) :
      IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + w)) :=
    hx (0, w) (hQV (mem_productTestDomain.mpr ⟨hzeroQ, hw⟩))
  have hη (u w : Z) : j (continuousRealLieAdjoint u w) = ⁅(u : L), s + j w⁆ := by
    have hus : ⁅(u : L), s⁆ = 0 := by
      rw [← lie_skew, (mem_adjointCentralizer_iff s (u : L)).mp u.2, neg_zero]
    change ⁅(u : L), (w : L)⁆ = ⁅(u : L), s + (w : L)⁆
    rw [lie_add, hus, zero_add]
  obtain ⟨S, hS, hfactor⟩ := exists_jacobianNormalizedRealAdjointSliceFactor he hi M hA hf hT
    (show -r < r by linarith) hQV hη
  let T₀ := restrictOpenDistribution (Ω' := chartTarget e) hA T
  have hT₀ := isInvariantUnderLinearFields_restrictOpen (A₀ := chartTarget e) hA hT
  have hT₀E := isBilinFormLaplacianEigendistribution_restrict (A₀ := chartTarget e) hA B hnd bL hTE
  have hfactor₀ (f) : jacobianNormalizedOpenChartDistribution he hi M hQV Subset.rfl T₀
      (realAdjointSliceTestSwap Q V f) = S (productFiberIntegralTest volume f) :=
    (DFunLike.congr_fun
      (jacobianNormalizedOpenChartDistribution_restrictTarget he hi M hQV hA T) _).trans
      (hfactor f)
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest volume hzeroQ
  have hSE := radialTest_eigen_of_chartFactor he hi hf M hQV hs hx hxV B hB hnd hSymm
    bL (Module.finBasis ℝ P) hT₀ hT₀E S hfactor₀ χ hχ
  refine ⟨e, V, r, he, hi, hA, hQV, hxV, S, hr, hV₀z, hf, hfactor,
    isInvariantUnderLinearFields_weightedSliceDistribution hxV hS, ?_⟩
  exact realAdjointCentralizerWeightedSliceFactor_eigen hs hxV B hB hnd hSymm
    (Module.finBasis ℝ P) S eigenvalue hSE

end Existence

end Langlands.Archimedean
