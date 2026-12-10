import Langlands.Geometry.Manifold.GroupAdjointDifferential
import Langlands.HarmonicAnalysis.Distribution.BoxDistributionFactorization
import Langlands.HarmonicAnalysis.Distribution.NormalizedOpenChartDistribution
import Langlands.Representation.Archimedean.ConjugationOrbitDirections

/-! # Distribution descent in adjoint slice coordinates -/

noncomputable section

open Function Set Filter TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

section InfinitesimalInvariance

variable {X L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {A : Opens L}

/-- Invariance under the divergence-corrected derivatives of a family of
linear vector fields on an open domain. -/
def IsInvariantUnderLinearFields (ρ : X → L →L[ℝ] L) (D : 𝓓'(A, ℂ)) : Prop :=
  ∀ x : X, D.comp (vectorFieldDivergenceTest (ρ x).contDiff.contDiffOn) = 0

end InfinitesimalInvariance

variable {E O Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable {e : OpenPartialHomeomorph (O × Z) E}
  (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
  (a : O → G) (ha : ContMDiff 𝓘(ℝ, O) I ∞ a) (b : Z → E)
  (heq : EqOn e (fun p ↦ groupTangentConjugation I (a p.1) (b p.2)) e.source)

include he ha heq in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ O] [FiniteDimensional ℝ Z] in
/-- In an adjoint slice chart, the orbit derivative is the adjoint
field determined by the right-translated tangent of the conjugator. -/
theorem fderiv_adjointSlice_orbit {p : O × Z} (hp : p ∈ e.source) (v : O) :
    fderiv ℝ e p (v, 0) =
      continuousLieAdjoint (G := G) I (rightLogarithmicDerivative I a p.1 v) (e p) := by
  let c := extChartAt I (1 : G)
  let B (q : O) := a q * (a p.1)⁻¹
  let K (q : O) : O × Z := (q, p.2)
  have hB0 : B p.1 = 1 := mul_inv_cancel _
  have hB : ContMDiff 𝓘(ℝ, O) I ∞ B := ha.mul contMDiff_const
  have hc : HasMFDerivAt I 𝓘(ℝ, E) c (B p.1) (ContinuousLinearMap.id ℝ E) := by
    rw [hB0]
    have h := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (1 : G))).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    exact h
  have hchart : HasFDerivAt (c ∘ B) (mfderiv 𝓘(ℝ, O) I B p.1) p.1 := by
    have h := (hc.comp p.1 (hB.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    change HasFDerivAt (c ∘ B) ((ContinuousLinearMap.id ℝ E).comp
      (mfderiv 𝓘(ℝ, O) I B p.1)) p.1 at h
    exact h.congr_fderiv (ContinuousLinearMap.id_comp _)
  have hAdj : HasFDerivAt (fun z : E ↦ (show E →L[ℝ] E from
      groupTangentConjugation I (c.symm z))) (continuousLieAdjoint (G := G) I) ((c ∘ B) p.1) := by
    simpa only [Function.comp_apply, hB0] using
      (hasFDerivAt_groupTangentConjugation_in_chart (G := G) I)
  have hK : HasFDerivAt K (ContinuousLinearMap.inl ℝ O Z) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hsrc : c.source ∈ 𝓝 (B p.1) := hB0 ▸ extChartAt_source_mem_nhds (I := I) (1 : G)
  have hloc : (fun q ↦ groupTangentConjugation I (c.symm ((c ∘ B) q)) (e p)) =ᶠ[𝓝 p.1] e ∘ K := by
    filter_upwards [hB.continuous.continuousAt.eventually hsrc,
      hK.continuousAt.eventually (e.open_source.mem_nhds hp)] with q hq hKq
    rw [Function.comp_apply, c.left_inv hq, Function.comp_apply, heq hKq, heq hp]
    change groupTangentConjugation I (B q) (groupTangentConjugation I (a p.1) (b p.2)) =
      groupTangentConjugation I (a q) (b p.2)
    rw [← ContinuousLinearMap.comp_apply, ← groupTangentConjugation_mul]
    simp [B, mul_assoc]
  let eval := ContinuousLinearMap.apply ℝ E (e p)
  have hd := eval.hasFDerivAt.comp p.1 (hAdj.comp p.1 hchart)
  have heK := ((he.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp
    p.1 hK
  have h := heK.unique (hd.congr_of_eventuallyEq hloc.symm)
  exact DFunLike.congr_fun h v

variable {A : Opens E} {U : Opens (O × Z)}
  (L : (O × Z) ≃L[ℝ] E) (hU : U ≤ chartSource e) (hA : e.target ⊆ A)
  (D : 𝓓'(A, ℂ))
  (hD : IsInvariantUnderLinearFields (continuousLieAdjoint (G := G) I) D)

include ha heq hD in
/-- The Jacobian-normalized restriction of an infinitesimally
adjoint-invariant distribution kills every constant orbit derivative. -/
theorem eval_jacobianNormalizedAdjointSlice_orbitDerivative_eq_zero
    (v : O) (f : 𝓓(U, ℝ)) :
    jacobianNormalizedOpenChartDistribution he hei L hU hA D
      (TestFunction.lineDerivCLM ℝ (v, (0 : Z)) f) = 0 := by
  let basis := Module.finBasis ℝ E
  let ad := continuousLieAdjoint (G := G) I
  let Y (j : Fin (Module.finrank ℝ E)) := chartVectorField e (ad (basis j))
  let β (j : Fin (Module.finrank ℝ E)) (p : O × Z) :=
    basis.coord j (rightLogarithmicDerivative I a p.1 v)
  let T := jacobianNormalizedOpenChartDistribution he hei L hU hA D
  have hY (j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (Y j) U :=
    (contDiffOn_chartVectorField he hei (ad (basis j)).contDiff.contDiffOn).mono hU
  have hβ (j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (β j) U :=
    ((basis.coord j).toContinuousLinearMap.contDiff.comp
      ((contDiff_rightLogarithmicDerivative I a ha v).comp contDiff_fst)).contDiffOn
  have hT (j : Fin (Module.finrank ℝ E)) (g : 𝓓(U, ℝ)) :
      T (vectorFieldDivergenceTest (hY j) g) = 0 := by
    have h := DFunLike.congr_fun
      (jacobianNormalizedOpenChartDistribution_comp_vectorFieldDivergenceTest he hei L hU hA D
        (ad (basis j)).contDiff) g
    rw [hD (basis j)] at h
    exact h
  have hsum (p : O × Z) (hp : p ∈ U) :
      (v, (0 : Z)) = ∑ j, β j p • Y j p := by
    let M := (ContinuousLinearMap.apply ℝ E (e p)).comp ad
    have hd := fderiv_chart_symm_apply_fderiv he hei (hU hp) (v, (0 : Z))
    rw [fderiv_adjointSlice_orbit I he a ha b heq (hU hp)] at hd
    have hre : ∑ j, β j p • basis j = rightLogarithmicDerivative I a p.1 v :=
      basis.sum_repr _
    change fderiv ℝ e.symm (e p) (M (rightLogarithmicDerivative I a p.1 v)) = _ at hd
    rw [← hre, map_sum, map_sum] at hd
    simpa only [map_smul, M, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      Y, chartVectorField] using hd.symm
  have hz := eval_vectorFieldDivergenceTest_eq_zero_of_weighted hY hβ
    (contDiffOn_const (c := (v, (0 : Z)))) hsum T hT f
  have hsign : vectorFieldDivergenceTest (Ω := U) (contDiffOn_const (c := (v, (0 : Z)))) f =
      -TestFunction.lineDerivCLM ℝ (v, (0 : Z)) f := by
    ext p
    rw [vectorFieldDivergenceTest_apply, neg_apply, lineDerivCLM_smoothTest_apply]
    simp [vectorFieldDivergence]
  rw [hsign, map_neg, neg_eq_zero] at hz
  exact hz

include ha heq hD in
/-- On a product with an orbit box, the normalized chart restriction
factors through integration in the orbit coordinates. -/
theorem exists_jacobianNormalizedAdjointSliceFactor {Q : Opens O} {V : Opens Z}
    (hQV : productTestDomain Q V ≤ chartSource e)
    {d : ℕ} (k₀ : (Fin d → ℝ) ≃L[ℝ] O) {l r : ℝ} (hlr : l < r)
    (hQ : k₀ ⁻¹' (Q : Set O) = openIntervalBox d l r) :
    ∃ (J : 𝓓(productTestDomain V (openIntervalBox d l r), ℝ) →L[ℝ] 𝓓(productTestDomain Q V, ℝ))
      (S : 𝓓'(V, ℂ)), (∀ f z t, J f (k₀ t, z) = f (z, t)) ∧
      ∀ f, jacobianNormalizedOpenChartDistribution he hei L hQV hA D (J f) =
        S (productFiberIntegralTest volume f) := by
  let W := productTestDomain V (openIntervalBox d l r)
  let k : (Z × (Fin d → ℝ)) ≃L[ℝ] O × Z :=
    ((ContinuousLinearEquiv.refl ℝ Z).prodCongr k₀).trans (ContinuousLinearEquiv.prodComm ℝ Z O)
  have hk (z : Z) (t : Fin d → ℝ) : k (z, t) = (k₀ t, z) := rfl
  have hWP : k ⁻¹' (productTestDomain Q V : Set (O × Z)) = W := by
    ext ⟨z, t⟩
    have ht := Set.ext_iff.mp hQ t
    change (k (z, t) ∈ productTestDomain Q V ↔ (z, t) ∈ W)
    simp only [hk, W, mem_productTestDomain]
    exact ⟨fun h ↦ ⟨h.2, ht.mp h.1⟩, fun h ↦ ⟨ht.mpr h.2, h.1⟩⟩
  have hPW : k.symm ⁻¹' (W : Set (Z × (Fin d → ℝ))) = productTestDomain Q V := by
    rw [← hWP, ← preimage_comp]
    simp
  let J := openLinearTestPullbackCLM k.symm hPW
  let T := (jacobianNormalizedOpenChartDistribution he hei L hQV hA D).comp J
  have hT (v : Fin d → ℝ) (g : 𝓓(W, ℝ)) : T (TestFunction.lineDerivCLM ℝ (0, v) g) = 0 := by
    have hkv : k.symm (k₀ v, 0) = (0, v) := k.symm_apply_apply (0, v)
    have h := openLinearTestPullbackCLM_lineDerivCLM k.symm hPW g (k₀ v, 0)
    rw [hkv] at h
    change jacobianNormalizedOpenChartDistribution he hei L hQV hA D
      (J (TestFunction.lineDerivCLM ℝ (0, v) g)) = 0
    rw [show J (TestFunction.lineDerivCLM ℝ (0, v) g) =
      TestFunction.lineDerivCLM ℝ (k₀ v, 0) (J g) from h]
    exact eval_jacobianNormalizedAdjointSlice_orbitDerivative_eq_zero
      I he hei a ha b heq L hQV hA D hD (k₀ v) (J g)
  have hmid : (fun _ : Fin d ↦ (l + r) / 2) ∈ openIntervalBox d l r := by
    apply mem_openIntervalBox.mpr
    intro i
    exact ⟨by linarith, by linarith⟩
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest volume hmid
  let R : 𝓓(V, ℝ) →L[ℝ] 𝓓(W, ℝ) :=
    productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ)
  refine ⟨J, T.comp R, fun f z t ↦ ?_, fun f ↦ ?_⟩
  · have hkt : k.symm (k₀ t, z) = (z, t) := k.symm_apply_apply (z, t)
    exact (openLinearTestPullbackCLM_apply k.symm hPW f _).trans (congrArg f hkt)
  · exact eval_eq_of_annihilates_boxDerivatives d hlr T hT χ hχ f

end Langlands.Archimedean
