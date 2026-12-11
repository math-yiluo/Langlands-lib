import Langlands.HarmonicAnalysis.Distribution.BilinFormLaplacianDistributionAction
import Langlands.Representation.Archimedean.RealAdjointCentralizerSliceWeightInvariance
import Langlands.Representation.Archimedean.RealReductiveTransverseWeightPotential

/-! # Quadratic intertwining on weighted real reductive slices -/

noncomputable section

open Set Module MeasureTheory TopologicalSpace
open scoped ContDiff Distributions
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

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

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- In the reductive case the square-root weight intertwines the radial and
constant centralizer quadratic test operators. -/
theorem realAdjointCentralizerRadialTestCLM_comp_harmonicSliceWeight {V : Opens Z}
    (hr : LieAlgebra.radical ℝ L = LieAlgebra.center ℝ L)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (hx : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (bP : Basis κ ℝ P) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs
    let bZ := Module.finBasis ℝ Z
    let hδ := contDiffOn_realAdjointCentralizerSliceWeight hx
    (realAdjointCentralizerRadialTestCLM hs hx B hB hnd hSymm bZ bP).comp
        (localScalarMultiplierCLM hδ) =
      (localScalarMultiplierCLM hδ).comp (bilinFormLaplacianTestCLM (E := Z) BZ hZ bZ) := by
  intro BZ hZ bZ hδ
  let hQ := contDiffOn_bilinFormLaplacianWeightPotential (E := Z) BZ hZ hδ
    (fun z hz ↦ (realAdjointCentralizerSliceWeight_pos (hx z hz)).ne')
  have hzero : localScalarMultiplierCLM hQ = 0 := by
    apply DFunLike.ext
    intro f
    ext z
    rw [localScalarMultiplierCLM_apply]
    change f z * bilinFormLaplacianWeightPotential (E := Z) BZ hZ
      (realAdjointCentralizerSliceWeight s) z = 0
    by_cases hz : z ∈ V
    · rw [realAdjointCentralizerSliceWeight_potential_eq_zero_of_radical_eq_center hr
        B hB hnd hSymm hs (adjointTransverseDeterminant_ne_zero_of_isUnit (hx z hz)), mul_zero]
    · rw [f.zero_on_compl hz]
      exact zero_mul _
  have h := realAdjointCentralizerRadialTestCLM_comp_sliceWeight hs hx B hB hnd hSymm bP
  change (localScalarMultiplierCLM hδ).comp
      (bilinFormLaplacianTestCLM (E := Z) BZ hZ bZ - localScalarMultiplierCLM hQ) = _ at h
  rw [hzero, sub_zero] at h
  exact h.symm

section Chart

variable {d : ℕ}

variable {e : OpenPartialHomeomorph ((Fin d → ℝ) × adjointCentralizer (K := ℝ) s) L}
  {Q : Opens (Fin d → ℝ)} {V : Opens (adjointCentralizer (K := ℝ) s)}
  (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
  (M : ((Fin d → ℝ) × adjointCentralizer (K := ℝ) s) ≃L[ℝ] L)
  (hU : productTestDomain Q V ≤ chartSource e)
  (hxV : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
  (χ : 𝓓(Q, ℝ))

/-- Weighted slice evaluation on a fixed orbit test, after the
Jacobian-normalized chart transfer. -/
def realAdjointCentralizerWeightedFactorMap : 𝓓'(chartTarget e, ℂ) →ₗ[ℂ] 𝓓'(V, ℂ) where
  toFun T := T.comp ((jacobianNormalizedOpenChartTestCLM he hi M hU Subset.rfl).comp
    ((realAdjointSliceProductTest χ).comp
      (localScalarMultiplierCLM (contDiffOn_realAdjointCentralizerSliceWeight hxV))))
  map_add' T S := by apply DFunLike.ext; intro f; rfl
  map_smul' c T := by apply DFunLike.ext; intro f; rfl

private theorem eval_realAdjointSliceProductTest_of_factor
    {T : 𝓓'(chartTarget e, ℂ)} {S : 𝓓'(V, ℂ)}
    (hS : ∀ g, jacobianNormalizedOpenChartDistribution he hi M hU Subset.rfl T
      (realAdjointSliceTestSwap Q V g) = S (productFiberIntegralTest volume g))
    (hχ : (∫ q, χ q) = 1) (f : 𝓓(V, ℝ)) :
    T (jacobianNormalizedOpenChartTestCLM he hi M hU Subset.rfl
      (realAdjointSliceProductTest χ f)) = S f := by
  let g : 𝓓(productTestDomain V Q, ℝ) :=
    productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ) f
  have hg : productFiberIntegralTest volume g = f := by
    ext z
    change (∫ q, χ q * f z) = f z
    rw [integral_mul_const, hχ, one_mul]
  exact (hS g).trans (congrArg S hg)

theorem realAdjointCentralizerWeightedFactorMap_eq_of_factor
    {T : 𝓓'(chartTarget e, ℂ)} {S : 𝓓'(V, ℂ)}
    (hS : ∀ g, jacobianNormalizedOpenChartDistribution he hi M hU Subset.rfl T
      (realAdjointSliceTestSwap Q V g) = S (productFiberIntegralTest volume g))
    (hχ : (∫ q, χ q) = 1) :
    realAdjointCentralizerWeightedFactorMap he hi M hU hxV χ T =
      realAdjointCentralizerWeightedSliceDistribution hxV S := by
  apply DFunLike.ext
  intro f
  exact eval_realAdjointSliceProductTest_of_factor he hi M hU χ hS hχ
    (localScalarMultiplierCLM (contDiffOn_realAdjointCentralizerSliceWeight hxV) f)

set_option maxHeartbeats 850000 in
/-- On an invariant distribution, weighted slice evaluation intertwines the
ambient and centralizer quadratic actions. -/
theorem realAdjointCentralizerWeightedFactorMap_bilinFormLaplacian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Fin d → L}
    (hf : EqOn e (realAdjointAffineSlice b s (realAdjointCentralizerInclusion s)) e.source)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (hx : ∀ p ∈ e.source, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + p.2)))
    (hr : LieAlgebra.radical ℝ L = LieAlgebra.center ℝ L)
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (bL : Basis ι ℝ L) (bP : Basis κ ℝ P)
    {T : 𝓓'(chartTarget e, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    {S : 𝓓'(V, ℂ)}
    (hS : ∀ g, jacobianNormalizedOpenChartDistribution he hi M hU Subset.rfl T
      (realAdjointSliceTestSwap Q V g) = S (productFiberIntegralTest volume g))
    (hχ : (∫ q, χ q) = 1) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs
    realAdjointCentralizerWeightedFactorMap he hi M hU hxV χ
      (bilinFormLaplacianDistributionAction B hnd bL T) =
      bilinFormLaplacianDistributionAction (E := Z) (Ω := V) BZ hZ (Module.finBasis ℝ Z)
        (realAdjointCentralizerWeightedFactorMap he hi M hU hxV χ T) := by
  intro BZ hZ
  let hδ := contDiffOn_realAdjointCentralizerSliceWeight hxV
  let bZ := Module.finBasis ℝ Z
  rw [realAdjointCentralizerWeightedFactorMap_eq_of_factor he hi M hU hxV χ hS hχ]
  apply DFunLike.ext
  intro f
  change T (bilinFormLaplacianTestCLM B hnd bL
    (jacobianNormalizedOpenChartTestCLM he hi M hU Subset.rfl
      (realAdjointSliceProductTest χ (localScalarMultiplierCLM hδ f)))) =
    S (localScalarMultiplierCLM hδ (bilinFormLaplacianTestCLM (E := Z) BZ hZ bZ f))
  rw [eval_realAdjointCentralizerSliceFactor_radialTest he hi hf M hU hs hx hxV
    B hB hnd hSymm bL bZ bP hT S hS χ hχ]
  exact congrArg S (DFunLike.congr_fun
    (realAdjointCentralizerRadialTestCLM_comp_harmonicSliceWeight hr hs hxV B hB hnd hSymm bP) f)

end Chart

end Langlands.Archimedean
