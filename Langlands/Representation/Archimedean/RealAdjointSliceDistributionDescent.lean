import Langlands.Geometry.Manifold.RealAdjointAffineSlice
import Langlands.Representation.Archimedean.AdjointSliceInfinitesimalInvariance

/-! # Distribution descent in real adjoint exponential coordinates -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
open Langlands.Algebra Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

section AffineSlice

variable {d : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Swap the coordinates of a product test function. -/
def realAdjointSliceTestSwap (Q : Opens (Fin d → ℝ)) (V : Opens Z) :
    𝓓(productTestDomain V Q, ℝ) →L[ℝ] 𝓓(productTestDomain Q V, ℝ) :=
  openLinearTestPullbackCLM (ContinuousLinearEquiv.prodComm ℝ (Fin d → ℝ) Z) (by
    ext p
    simp [mem_productTestDomain, and_comm])

@[simp]
theorem realAdjointSliceTestSwap_apply {Q : Opens (Fin d → ℝ)} {V : Opens Z}
    (f : 𝓓(productTestDomain V Q, ℝ)) (p : (Fin d → ℝ) × Z) :
    realAdjointSliceTestSwap Q V f p = f (p.2, p.1) :=
  openLinearTestPullbackCLM_apply _ _ f p

variable [FiniteDimensional ℝ Z]

variable {e : OpenPartialHomeomorph ((Fin d → ℝ) × Z) L}
  {A : Opens L} {U : Opens ((Fin d → ℝ) × Z)}
  (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
  (B : ((Fin d → ℝ) × Z) ≃L[ℝ] L) (hA : e.target ⊆ A)
  {b : Fin d → L} {s : L} {j : Z →L[ℝ] L}
  {D : 𝓓'(A, ℂ)}

/-- The normalized pullback annihilates the derivatives in the orbit coordinates. -/
theorem eval_jacobianNormalizedRealAdjointSlice_orbitDerivative_eq_zero
    (hf : EqOn e (realAdjointAffineSlice b s j) e.source)
    (hD : IsInvariantUnderLinearFields continuousRealLieAdjoint D)
    (hU : U ≤ chartSource e) (u : Fin d → ℝ) (f : 𝓓(U, ℝ)) :
    jacobianNormalizedOpenChartDistribution he hi B hU hA D
      (TestFunction.lineDerivCLM ℝ (u, (0 : Z)) f) = 0 := by
  have hc : ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × Z ↦ adjointParameterDirection b p.1 u) :=
    (contDiff_adjointParameterDirection b u).comp contDiff_fst
  have hd (p : (Fin d → ℝ) × Z) (hp : p ∈ U) :
      fderiv ℝ e p (u, (0 : Z)) =
        continuousRealLieAdjoint (adjointParameterDirection b p.1 u) (e p) := by
    have hloc : (e : (Fin d → ℝ) × Z → L) =ᶠ[nhds p] realAdjointAffineSlice b s j :=
      Filter.mem_of_superset (e.open_source.mem_nhds (hU hp)) hf
    rw [hloc.fderiv_eq, fderiv_realAdjointAffineSlice]
    simp [hf (hU hp)]
  have h := eval_chartDistribution_eq_zero_of_liftedLinearField he hi B hU hA hD
    (contDiffOn_const (c := (u, (0 : Z)))) hc.contDiffOn hd f
  have hsign : vectorFieldDivergenceTest (Ω := U) (contDiffOn_const (c := (u, (0 : Z)))) f =
      -TestFunction.lineDerivCLM ℝ (u, (0 : Z)) f := by
    ext p
    rw [vectorFieldDivergenceTest_apply, neg_apply, lineDerivCLM_smoothTest_apply]
    simp [vectorFieldDivergence]
  rwa [hsign, map_neg, neg_eq_zero] at h

/-- On an orbit box, the normalized pullback factors through orbit integration.
The factor is infinitesimally invariant under the linear symmetries of the slice. -/
theorem exists_jacobianNormalizedRealAdjointSliceFactor
    (hf : EqOn e (realAdjointAffineSlice b s j) e.source)
    (hD : IsInvariantUnderLinearFields continuousRealLieAdjoint D)
    {V : Opens Z} {l r : ℝ} (hlr : l < r)
    (hQV : productTestDomain (openIntervalBox d l r) V ≤ chartSource e)
    {X : Type*} {τ : X → L} {η : X → Z →L[ℝ] Z}
    (hη : ∀ y w, j (η y w) = ⁅τ y, s + j w⁆) :
    ∃ S : 𝓓'(V, ℂ), IsInvariantUnderLinearFields η S ∧
      ∀ f, jacobianNormalizedOpenChartDistribution he hi B hQV hA D
        (realAdjointSliceTestSwap (openIntervalBox d l r) V f) =
          S (productFiberIntegralTest volume f) := by
  let Q := openIntervalBox d l r
  let J := realAdjointSliceTestSwap Q V
  let T := (jacobianNormalizedOpenChartDistribution he hi B hQV hA D).comp J
  have hT (u : Fin d → ℝ) (g : 𝓓(productTestDomain V Q, ℝ)) :
      T (TestFunction.lineDerivCLM ℝ (0, u) g) = 0 := by
    have h : J (TestFunction.lineDerivCLM ℝ (0, u) g) =
        TestFunction.lineDerivCLM ℝ (u, (0 : Z)) (J g) :=
      openLinearTestPullbackCLM_lineDerivCLM
        (ContinuousLinearEquiv.prodComm ℝ (Fin d → ℝ) Z) _ g (u, 0)
    change jacobianNormalizedOpenChartDistribution he hi B hQV hA D
      (J (TestFunction.lineDerivCLM ℝ (0, u) g)) = 0
    rw [h]
    exact eval_jacobianNormalizedRealAdjointSlice_orbitDerivative_eq_zero he hi B hA hf hD hQV u _
  have hmid : (fun _ : Fin d ↦ (l + r) / 2) ∈ Q := by
    apply mem_openIntervalBox.mpr
    intro i
    exact ⟨by linarith, by linarith⟩
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest volume hmid
  let R : 𝓓(V, ℝ) →L[ℝ] 𝓓(productTestDomain V Q, ℝ) :=
    productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ)
  have hS (f : 𝓓(productTestDomain V Q, ℝ)) :
      T f = (T.comp R) (productFiberIntegralTest volume f) :=
    eval_eq_of_annihilates_boxDerivatives d hlr T hT χ hχ f
  refine ⟨T.comp R, ?_, hS⟩
  exact isInvariantUnderLinearFields_affineAdjointSliceFactor he hi B hQV hA hD
    (contDiff_adjointParameterProduct b) (adjointParameterProduct_map_lie b)
    hf (fun y w ↦ hη y w) (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) hlr
    (fun f z t ↦ realAdjointSliceTestSwap_apply f (t, z)) hS

end AffineSlice

section Centralizer

variable {s : L}

local notation "Z" => adjointCentralizer (K := ℝ) s
local notation "d" => Module.finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ L s))
local notation "O" => Fin d → ℝ

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z

private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z

private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace

private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace

private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

set_option maxHeartbeats 800000 in
/-- On a neighborhood of a point of an affine centralizer slice with
invertible transverse differential, the normalized pullback of an
infinitesimally invariant distribution is a product with an infinitesimally
invariant distribution on the centralizer. -/
theorem exists_jacobianNormalizedRealAdjointCentralizerSliceFactor
    {A : Opens L} {D : 𝓓'(A, ℂ)} (hD : IsInvariantUnderLinearFields continuousRealLieAdjoint D)
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) (z : Z)
    (hz : IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (hAz : s + realAdjointCentralizerInclusion s z ∈ A) :
    ∃ (e : OpenPartialHomeomorph (O × Z) L) (V : Opens Z) (r : ℝ)
      (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
      (hA : e.target ⊆ A)
      (hQV : productTestDomain (openIntervalBox d (-r) r) V ≤ chartSource e)
      (S : 𝓓'(V, ℂ)),
      0 < r ∧ z ∈ V ∧
      EqOn e (realAdjointAffineSlice (realAdjointCentralizerDirections s) s
        (realAdjointCentralizerInclusion s)) e.source ∧
      IsInvariantUnderLinearFields continuousRealLieAdjoint S ∧
      ∀ f, jacobianNormalizedOpenChartDistribution he hi
        (realAdjointCentralizerSliceEquiv s hs z hz) hQV hA D
        (realAdjointSliceTestSwap (openIntervalBox d (-r) r) V f) =
          S (productFiberIntegralTest volume f) := by
  let b := realAdjointCentralizerDirections s
  let j := realAdjointCentralizerInclusion s
  let B := realAdjointCentralizerSliceEquiv s hs z hz
  obtain ⟨e, he0, hA, hf, he, hi⟩ := exists_realAdjointAffineSlice_chart b s j z B
    A.isOpen hAz (realAdjointCentralizerSliceEquiv_apply s hs z hz)
  obtain ⟨U, W, hU, hU0, hW, hWz, hprod⟩ :=
    mem_nhds_prod_iff'.mp (e.open_source.mem_nhds he0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hU0)
  let V : Opens Z := ⟨W, hW⟩
  have hQV : productTestDomain (openIntervalBox d (-r) r) V ≤ chartSource e := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_productTestDomain.mp hp
    refine hprod ⟨hball ?_, hp₂⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i
    exact abs_lt.mpr (mem_openIntervalBox.mp hp₁ i)
  have hη (y w : Z) : j (continuousRealLieAdjoint y w) = ⁅(y : L), s + j w⁆ := by
    have hys : ⁅(y : L), s⁆ = 0 := by
      rw [← lie_skew, (mem_adjointCentralizer_iff s (y : L)).mp y.2, neg_zero]
    change ⁅(y : L), (w : L)⁆ = ⁅(y : L), s + (w : L)⁆
    rw [lie_add, hys, zero_add]
  obtain ⟨S, hS, hfactor⟩ := exists_jacobianNormalizedRealAdjointSliceFactor he hi B hA hf hD
    (show -r < r by linarith) hQV hη
  exact ⟨e, V, r, he, hi, hA, hQV, S, hr, hWz, hf, hS, hfactor⟩

end Centralizer

end Langlands.Archimedean
