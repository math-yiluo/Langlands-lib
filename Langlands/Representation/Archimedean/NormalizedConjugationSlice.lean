import Langlands.HarmonicAnalysis.Distribution.BoxDistributionFactorization
import Langlands.HarmonicAnalysis.Distribution.LinearTestCoordinates
import Langlands.HarmonicAnalysis.Distribution.LocalDensityNormalization
import Langlands.Representation.Archimedean.ConjugationOrbitDirections

/-! # Local factorization of a normalized conjugation distribution -/

noncomputable section

open Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction Langlands.HarmonicAnalysis

variable {E O Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  (x : G) (e : OpenPartialHomeomorph (O × Z) G)
  (he : ContMDiffOn 𝓘(ℝ, O × Z) I ∞ e e.source)
  (hs : ContMDiffOn I 𝓘(ℝ, O × Z) ∞ e.symm e.target)
  (hx : e.target ⊆ (extChartAt I x).source)
  {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ}
  (hD : IsConjugationInvariantDistribution I D)

variable {ρ : O × Z → ℝ}
  (hρ : ContDiffOn ℝ ∞ ρ (localCoordinateDomain I x e))
  (hpos : ∀ p ∈ localCoordinateDomain I x e, 0 < ρ p)
  (hdiv : ∀ X : GroupLieAlgebra I G,
    HasZeroWeightedDivergence (localCoordinateDomain I x e) ρ (coordinateConjugationField I e X))

local notation "Ω" => localCoordinateDomain I x e

/-- Write the coordinate functional on real tests after removing the given
positive smooth density. -/
def normalizedConjugationCoordinateDistribution : 𝓓'(Ω, ℂ) :=
  localDensityNormalizedDistribution hρ hpos
    (complexDistributionRealTests (hD.1.localCoordinatesCLM I x e hs))

variable (a : O → G) (ha : ContMDiff 𝓘(ℝ, O) I ∞ a) (b : Z → G)
  (hφ : EqOn e (fun p : O × Z ↦ a p.1 * b p.2 * (a p.1)⁻¹) e.source)

include he hx hdiv ha hφ in
/-- In a conjugation chart whose fields preserve the density, the normalized
distribution has zero derivatives in the constant orbit directions. -/
theorem eval_normalizedConjugationCoordinateDistribution_orbitDerivative_eq_zero
    (v : O) (f : 𝓓(Ω, ℝ)) :
    normalizedConjugationCoordinateDistribution I x e hs hD hρ hpos
      (TestFunction.lineDerivCLM ℝ (v, 0) f) = 0 := by
  let basis := Module.finBasis ℝ E
  let V (j : Fin (Module.finrank ℝ E)) := coordinateConjugationField I e (basis j)
  obtain ⟨β, hβ, hfield⟩ :=
    exists_smooth_coefficients_coordinateConjugationField I e hs a ha b hφ v basis
  have hV (j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (V j) Ω :=
    (contDiffOn_coordinateConjugationField I e he hs (basis j)).mono fun _ hz ↦ hz.1
  have hT (j : Fin (Module.finrank ℝ E)) (g : 𝓓(Ω, ℝ)) :
      complexDistributionRealTests (hD.1.localCoordinatesCLM I x e hs)
        (smoothVectorFieldDerivativeTest (hV j) g) = 0 :=
    hD.eval_coordinateConjugationField_realTests_eq_zero I e he hs x hx (basis j) g
  have hd : TestFunction.lineDerivCLM ℝ (v, (0 : Z)) f =
      smoothVectorFieldDerivativeTest (contDiffOn_const (c := (v, (0 : Z)))) f := by
    ext p
    rw [lineDerivCLM_smoothTest_apply, smoothVectorFieldDerivativeTest_apply]
  rw [hd]
  exact eval_localDensityNormalizedDistribution_constantDerivative_eq_zero hρ hpos hV
    (fun j ↦ (hβ j).contDiffOn) (fun j ↦ hdiv (basis j)) (v, 0)
    (fun p hp ↦ hfield p hp.1) _ hT f

include he hx hdiv ha hφ in
/-- The normalized distribution on a conjugation chart factors through integration
over an open box in the orbit coordinates. The remaining functional is a
distribution on the slice parameter domain. -/
theorem exists_normalizedConjugationSliceFactor
    {d : ℕ} (k₀ : (Fin d → ℝ) ≃L[ℝ] O) {l r : ℝ} (hlr : l < r)
    {Q : Opens O} (hQ : k₀ ⁻¹' (Q : Set O) = openIntervalBox d l r)
    (U : Opens Z) (hU : productTestDomain Q U ≤ Ω) :
    ∃ (J : 𝓓(productTestDomain U (openIntervalBox d l r), ℝ) →L[ℝ] 𝓓(Ω, ℝ)) (S : 𝓓'(U, ℂ)),
      (∀ f z t, J f (k₀ t, z) = f (z, t)) ∧
      ∀ f, normalizedConjugationCoordinateDistribution I x e hs hD hρ hpos (J f) =
        S (productFiberIntegralTest volume f) := by
  let P := productTestDomain Q U
  let W := productTestDomain U (openIntervalBox d l r)
  let k : (Z × (Fin d → ℝ)) ≃L[ℝ] O × Z :=
    ((ContinuousLinearEquiv.refl ℝ Z).prodCongr k₀).trans (ContinuousLinearEquiv.prodComm ℝ Z O)
  have hk (z : Z) (t : Fin d → ℝ) : k (z, t) = (k₀ t, z) := rfl
  have hWP : k ⁻¹' (P : Set (O × Z)) = W := by
    ext p
    rcases p with ⟨z, t⟩
    have ht := Set.ext_iff.mp hQ t
    change (k (z, t) ∈ P ↔ (z, t) ∈ W)
    simp only [hk, P, W, mem_productTestDomain]
    exact ⟨fun h ↦ ⟨h.2, ht.mp h.1⟩, fun h ↦ ⟨ht.mpr h.2, h.1⟩⟩
  have hPW : k.symm ⁻¹' (W : Set (Z × (Fin d → ℝ))) = P := by
    rw [← hWP, ← preimage_comp]
    simp
  let push := openLinearTestPullbackCLM k.symm hPW
  let j : 𝓓(P, ℝ) →L[ℝ] 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ
  let J := j.comp push
  let T := normalizedConjugationCoordinateDistribution I x e hs hD hρ hpos
  let T' := T.comp J
  have hj (g : 𝓓(P, ℝ)) : (j g : O × Z → ℝ) = g := by
    change ((TestFunction.monoCLM ℝ g : 𝓓(Ω, ℝ)) : O × Z → ℝ) = (g : O × Z → ℝ)
    simp [TestFunction.monoCLM_apply, show P ≤ Ω from hU]
  have hjder (u : O × Z) (g : 𝓓(P, ℝ)) :
      j (TestFunction.lineDerivCLM ℝ u g) = TestFunction.lineDerivCLM ℝ u (j g) := by
    ext p
    rw [show j (TestFunction.lineDerivCLM ℝ u g) p = TestFunction.lineDerivCLM ℝ u g p
      from congrFun (hj _) p, lineDerivCLM_smoothTest_apply, lineDerivCLM_smoothTest_apply, hj]
  have hT' (v : Fin d → ℝ) (g : 𝓓(W, ℝ)) : T' (TestFunction.lineDerivCLM ℝ (0, v) g) = 0 := by
    have hkv : k.symm (k₀ v, 0) = (0, v) := k.symm_apply_apply (0, v)
    have hh := openLinearTestPullbackCLM_lineDerivCLM k.symm hPW g (k₀ v, 0)
    rw [hkv] at hh
    change T (j (push (TestFunction.lineDerivCLM ℝ (0, v) g))) = 0
    rw [show push (TestFunction.lineDerivCLM ℝ (0, v) g) =
      TestFunction.lineDerivCLM ℝ (k₀ v, 0) (push g) from hh, hjder]
    exact eval_normalizedConjugationCoordinateDistribution_orbitDerivative_eq_zero I x e he hs hx
      hD hρ hpos hdiv a ha b hφ (k₀ v) (j (push g))
  have hmid : (fun _ : Fin d ↦ (l + r) / 2) ∈ openIntervalBox d l r := by
    apply mem_openIntervalBox.mpr
    intro i
    exact ⟨by linarith, by linarith⟩
  obtain ⟨χ, _, hχ⟩ := exists_normalized_smoothTest volume hmid
  let R : 𝓓(U, ℝ) →L[ℝ] 𝓓(W, ℝ) :=
    productKernelTestCLM (TestFunction.postcompCLM (ContinuousLinearMap.mul ℝ ℝ) χ)
  refine ⟨J, T'.comp R, fun f z t ↦ ?_, fun f ↦ ?_⟩
  · have hkt : k.symm (k₀ t, z) = (z, t) := k.symm_apply_apply (z, t)
    change j (push f) (k₀ t, z) = _
    rw [show j (push f) (k₀ t, z) = push f (k₀ t, z) from congrFun (hj _) _]
    exact (openLinearTestPullbackCLM_apply k.symm hPW f _).trans (congrArg f hkt)
  · exact eval_eq_of_annihilates_boxDerivatives d hlr T' hT' χ hχ f

end Langlands.Archimedean
