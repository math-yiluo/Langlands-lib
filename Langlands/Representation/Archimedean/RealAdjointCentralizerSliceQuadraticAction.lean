import Langlands.Representation.Archimedean.RealAdjointCentralizerQuadraticTestTransport
import Langlands.Representation.Archimedean.RealAdjointSliceDistributionDescent

/-! # The quadratic action on an affine real adjoint slice factor -/

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

section ProductTest

variable {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Q : Opens (Fin d → ℝ)} {V : Opens Y}

local notation "O" => Fin d → ℝ
local notation "E" => O × Y

/-- Multiply a test in the slice variable by a fixed test in the orbit variable. -/
def realAdjointSliceProductTest (χ : 𝓓(Q, ℝ)) :
    𝓓(V, ℝ) →L[ℝ] 𝓓(productTestDomain Q V, ℝ) :=
  (realAdjointSliceTestSwap Q V).comp
    (productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ))

@[simp]
theorem realAdjointSliceProductTest_apply (χ : 𝓓(Q, ℝ)) (f : 𝓓(V, ℝ)) (p : E) :
    realAdjointSliceProductTest χ f p = χ p.1 * f p.2 := by
  rw [realAdjointSliceProductTest, ContinuousLinearMap.comp_apply, realAdjointSliceTestSwap_apply,
    productKernelTestCLM_apply]
  rfl

private theorem fderiv_realAdjointSliceProductTest_vertical
    (χ : 𝓓(Q, ℝ)) (f : 𝓓(V, ℝ)) (p : E) (w : Y) :
    fderiv ℝ (realAdjointSliceProductTest χ f) p (0, w) = χ p.1 * fderiv ℝ f p.2 w := by
  let F := ContinuousLinearMap.fst ℝ O Y
  let S := ContinuousLinearMap.snd ℝ O Y
  have hχ := ((χ.contDiff.differentiable (by simp) (F p)).hasFDerivAt.comp p F.hasFDerivAt)
  have hf := ((f.contDiff.differentiable (by simp) (S p)).hasFDerivAt.comp p S.hasFDerivAt)
  have h := (hχ.mul hf).fderiv
  change fderiv ℝ (fun p : E ↦ χ p.1 * f p.2) p = _ at h
  rw [funext fun q ↦ realAdjointSliceProductTest_apply χ f q, h]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  change χ p.1 * fderiv ℝ f p.2 w + f p.2 * fderiv ℝ χ p.1 0 = _
  rw [map_zero, mul_zero, add_zero]

theorem lineDerivCLM_realAdjointSliceProductTest (χ : 𝓓(Q, ℝ)) (f : 𝓓(V, ℝ)) (w : Y) :
    TestFunction.lineDerivCLM ℝ (0, w) (realAdjointSliceProductTest χ f) =
      realAdjointSliceProductTest χ (TestFunction.lineDerivCLM ℝ w f) := by
  ext p
  rw [lineDerivCLM_smoothTest_apply, realAdjointSliceProductTest_apply,
    lineDerivCLM_smoothTest_apply, fderiv_realAdjointSliceProductTest_vertical]

theorem verticalBilinFormLaplacianTestCLM_realAdjointSliceProductTest
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm ℝ Y)
    (hB : B.Nondegenerate) (b : Basis ι ℝ Y) (χ : 𝓓(Q, ℝ)) (f : 𝓓(V, ℝ)) :
    verticalBilinFormLaplacianTestCLM B hB b (realAdjointSliceProductTest χ f) =
      realAdjointSliceProductTest χ (bilinFormLaplacianTestCLM B hB b f) := by
  simp only [verticalBilinFormLaplacianTestCLM, bilinFormLaplacianTestCLM, sum_apply,
    ContinuousLinearMap.comp_apply, lineDerivCLM_realAdjointSliceProductTest, map_sum]

theorem contDiffOn_realAdjointSliceVerticalField {W : Y → Y}
    (hW : ContDiffOn ℝ ∞ W V) :
    ContDiffOn ℝ ∞ (fun p : E ↦ ((0 : O), W p.2)) (productTestDomain Q V) :=
  contDiffOn_const.prodMk (hW.comp contDiff_snd.contDiffOn
    fun _ hp ↦ (mem_productTestDomain.mp hp).2)

variable [FiniteDimensional ℝ Y]

private theorem vectorFieldDivergence_realAdjointSliceVerticalField {W : Y → Y}
    {p : E} (hW : DifferentiableAt ℝ W p.2) :
    vectorFieldDivergence (fun q : E ↦ ((0 : O), W q.2)) p = vectorFieldDivergence W p.2 := by
  let S := ContinuousLinearMap.snd ℝ O Y
  have h := (hasFDerivAt_const (𝕜 := ℝ) (0 : O) p).prodMk
    (hW.hasFDerivAt.comp p S.hasFDerivAt)
  have hD : fderiv ℝ (fun q : E ↦ ((0 : O), W q.2)) p =
      (0 : O →L[ℝ] O).prodMap (fderiv ℝ W p.2) := h.fderiv
  rw [vectorFieldDivergence, hD, ContinuousLinearMap.coe_prodMap,
    ContinuousLinearMap.toLinearMap_zero, LinearMap.trace_prodMap', map_zero, zero_add]
  rfl

theorem vectorFieldDivergenceTest_realAdjointSliceProductTest
    {W : Y → Y} (hW : ContDiffOn ℝ ∞ W V) (χ : 𝓓(Q, ℝ)) (f : 𝓓(V, ℝ)) :
    vectorFieldDivergenceTest (contDiffOn_realAdjointSliceVerticalField (Q := Q) hW)
      (realAdjointSliceProductTest χ f) =
        realAdjointSliceProductTest χ (vectorFieldDivergenceTest hW f) := by
  ext p
  by_cases hp : p ∈ productTestDomain Q V
  · have hpV := (mem_productTestDomain.mp hp).2
    have hd := (hW.contDiffAt (V.isOpen.mem_nhds hpV)).differentiableAt (by simp)
    rw [vectorFieldDivergenceTest_apply, realAdjointSliceProductTest_apply, realAdjointSliceProductTest_apply,
      vectorFieldDivergenceTest_apply, vectorFieldDivergence_realAdjointSliceVerticalField hd,
      fderiv_realAdjointSliceProductTest_vertical]
    ring
  · rw [TestFunction.zero_on_compl _ hp, TestFunction.zero_on_compl _ hp]

end ProductTest

private theorem bilinFormLaplacianTestCLM_eq_of_basis
    {X ι κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Ω : Opens X}
    (B : LinearMap.BilinForm ℝ X) (hB : B.Nondegenerate)
    (b : Basis ι ℝ X) (c : Basis κ ℝ X) :
    bilinFormLaplacianTestCLM (Ω := Ω) B hB b = bilinFormLaplacianTestCLM B hB c := by
  apply ContinuousLinearMap.ext
  intro f
  ext x
  rw [bilinFormLaplacianTestCLM_apply, bilinFormLaplacianTestCLM_apply,
    bilinFormLaplacian_basis_independent B hB b c]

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

section SliceAction

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "O" => Fin d → ℝ
local notation "ChartSpace" => O × Z

omit [DecidableEq κ] in
private theorem contDiffOn_realAdjointCentralizerTranslatedRadialDrift
    {V : Opens Z} (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) (cP : Basis κ ℝ P) (bP : κ → P)
    (hx : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z))) :
    ContDiffOn ℝ ∞ (fun z : Z ↦ realAdjointCentralizerRadialDrift hs cP bP (⟨s, lie_self s⟩ + z)) V :=
  (contDiffOn_realAdjointCentralizerRadialDrift hs cP bP).comp
    (contDiff_const.add contDiff_id).contDiffOn hx

/-- The transpose of the quadratic radial operator on tests in the affine centralizer slice. -/
def realAdjointCentralizerRadialTestCLM {V : Opens Z}
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (hx : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L)
    (hnd : B.Nondegenerate) (hSymm : B.IsSymm) (bZ : Basis ι ℝ Z) (bP : Basis κ ℝ P) :
    𝓓(V, ℝ) →L[ℝ] 𝓓(V, ℝ) :=
  let cP := (B.restrict P).dualBasis (nondegenerate_restrict_adjointRange B hB hnd hSymm hs) bP
  bilinFormLaplacianTestCLM (E := Z) (B.restrict (Z).toSubmodule)
      (nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs) bZ +
    vectorFieldDivergenceTest (contDiffOn_realAdjointCentralizerTranslatedRadialDrift hs cP bP hx)

set_option maxHeartbeats 850000 in
/-- Testing the ambient quadratic action on a normalized product test evaluates
the transposed quadratic radial action on the slice factor. -/
theorem eval_realAdjointCentralizerSliceFactor_radialTest
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {e : OpenPartialHomeomorph ChartSpace L} {b : Fin d → L} {Q : Opens O} {V : Opens Z}
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hf : EqOn e (realAdjointAffineSlice b s (realAdjointCentralizerInclusion s)) e.source)
    (M : ChartSpace ≃L[ℝ] L) (hU : productTestDomain Q V ≤ chartSource e)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (hx : ∀ p ∈ e.source, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + p.2)))
    (hxV : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (bL : Basis ρ ℝ L) (bZ : Basis ι ℝ Z) (bP : Basis κ ℝ P)
    {T : 𝓓'(chartTarget e, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    (S : 𝓓'(V, ℂ))
    (hS : ∀ g, jacobianNormalizedOpenChartDistribution he hi M hU Subset.rfl T
      (realAdjointSliceTestSwap Q V g) = S (productFiberIntegralTest volume g))
    (χ : 𝓓(Q, ℝ)) (hχ : (∫ q, χ q) = 1) (f : 𝓓(V, ℝ)) :
    T (bilinFormLaplacianTestCLM B hnd bL
      (jacobianNormalizedOpenChartTestCLM he hi M hU (A := chartTarget e) Subset.rfl
        (realAdjointSliceProductTest χ f))) =
      S (realAdjointCentralizerRadialTestCLM hs hxV B hB hnd hSymm bZ bP f) := by
  let D := jacobianNormalizedOpenChartDistribution he hi M hU Subset.rfl T
  let R := realAdjointSliceProductTest (V := V) χ
  let K := productKernelTestCLM (U := V)
    (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ)
  have hR (g : 𝓓(V, ℝ)) : D (R g) = S g := by
    change D (realAdjointSliceTestSwap Q V (K g)) = S g
    rw [show D (realAdjointSliceTestSwap Q V (K g)) = _ from hS (K g)]
    congr 1
    ext z
    change (∫ q, χ q * g z) = g z
    rw [integral_mul_const, hχ, one_mul]
  let cP := (B.restrict P).dualBasis (nondegenerate_restrict_adjointRange B hB hnd hSymm hs) bP
  let hDrift := contDiffOn_realAdjointCentralizerTranslatedRadialDrift hs cP bP hxV
  let hVd := contDiffOn_realAdjointSliceVerticalField (Q := Q) hDrift
  let BZ := B.restrict (Z).toSubmodule
  let hZ := nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs
  let LZ := bilinFormLaplacianTestCLM (E := Z) (Ω := V) BZ hZ bZ
  have h := eval_jacobianNormalizedRealAdjointCentralizer_bilinFormLaplacianTest
    he hi hf M hU hs hx B hB hnd hSymm bZ bP hT (R f)
  change T (bilinFormLaplacianTestCLM B hnd (realAdjointCentralizerSplitBasis hs bZ bP)
    (jacobianNormalizedOpenChartTestCLM he hi M hU Subset.rfl (R f))) =
    D (verticalBilinFormLaplacianTestCLM (Y := Z) BZ hZ bZ (R f) +
      vectorFieldDivergenceTest hVd (R f)) at h
  rw [bilinFormLaplacianTestCLM_eq_of_basis B hnd bL (realAdjointCentralizerSplitBasis hs bZ bP), h]
  have hv : vectorFieldDivergenceTest hVd (R f) = R (vectorFieldDivergenceTest hDrift f) :=
    vectorFieldDivergenceTest_realAdjointSliceProductTest hDrift χ f
  have hlap : verticalBilinFormLaplacianTestCLM (Y := Z) BZ hZ bZ (R f) = R (LZ f) :=
    verticalBilinFormLaplacianTestCLM_realAdjointSliceProductTest (Y := Z) BZ hZ bZ χ f
  rw [hlap, hv, ← map_add, hR]
  rfl

end SliceAction

end Langlands.Archimedean
