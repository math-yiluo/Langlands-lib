import Langlands.Representation.Archimedean.HarishChandraExponentialRadialProduct
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceDensity

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction
open Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]
  [I.Boundaryless] [T2Space G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "Test" => ManifoldTestFunction I G
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

omit [I.Boundaryless] [T2Space G] in
/-- The transpose of the radial Casimir on density-normalized slice tests. -/
def fixedLieAlgebraRadialCasimirTest
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℝ (realAdjointFixedSubalgebra I a))
    {V : Opens Fixed(a)} {σ : Fixed(a) → ℝ} (hσ : ContDiffOn ℝ ∞ σ V)
    (hσpos : ∀ z ∈ V, 0 < σ z) : 𝓓(V, ℝ) →L[ℝ] 𝓓(V, ℝ) :=
  (fixedLieAlgebraDensityCasimirTest I hclass a ha c hσ).comp
    (localScalarMultiplierCLM (hσ.inv fun z hz => (hσpos z hz).ne'))

private theorem scalarMultiplier_inverse_test {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Opens F} {s : F → ℝ} (hs : ContDiffOn ℝ ∞ s U) (hn : ∀ p ∈ U, 0 < s p)
    (u : 𝓓(U, ℝ)) :
    localScalarMultiplierCLM hs (localScalarMultiplierCLM (hs.inv fun p hp => (hn p hp).ne') u) = u := by
  ext p
  by_cases hp : p ∈ U
  · simp only [localScalarMultiplierCLM_apply, mul_assoc]
    change u p * ((s p)⁻¹ * s p) = u p
    rw [inv_mul_cancel₀ (hn p hp).ne', mul_one]
  · rw [TestFunction.zero_on_compl _ hp, u.zero_on_compl hp]

omit [I.Boundaryless] [T2Space G] in
set_option maxHeartbeats 1500000 in
/-- A fixed normalized orbit test transfers a factored chart eigen-equation
    to the radial operator on the fixed Lie algebra. -/
theorem eval_fixedLieAlgebraRadialCasimir_of_productFactor
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Module.Basis κ ℝ (realAdjointFixedSubalgebra I a))
    {Q : Opens Orbit(a)} {V : Opens Fixed(a)} {ρ : Params(a) → ℝ} {j : Orbit(a) → ℝ} {σ : Fixed(a) → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (productTestDomain Q V))
    (hj : ContDiffOn ℝ ∞ j Q) (hjpos : ∀ x ∈ Q, 0 < j x)
    (hσ : ContDiffOn ℝ ∞ σ V) (hσpos : ∀ z ∈ V, 0 < σ z)
    (hfactor : EqOn ρ (fun p => j p.1 * σ p.2) (productTestDomain Q V))
    (T : 𝓓'(productTestDomain Q V, ℂ)) (S : 𝓓'(V, ℂ))
    (χ : 𝓓(Q, ℝ)) (hχ : ∀ g, T (fixedParameterProductTestCLM χ g) = S g)
    (eigenvalue : ℂ) (heigen : ∀ u, T (fixedParameterDensityCasimirTest I hclass a ha c hρ u) =
      eigenvalue * T (localScalarMultiplierCLM hρ u)) :
    ∀ g, S (fixedLieAlgebraRadialCasimirTest I hclass a ha c hσ hσpos g) = eigenvalue * S g := by
  intro g
  let χ' := localScalarMultiplierCLM (hj.inv fun x hx => (hjpos x hx).ne') χ
  let g' := localScalarMultiplierCLM (hσ.inv fun z hz => (hσpos z hz).ne') g
  let u := fixedParameterProductTestCLM χ' g'
  have hχ' : localScalarMultiplierCLM hj χ' = χ := scalarMultiplier_inverse_test hj hjpos χ
  have hg' : localScalarMultiplierCLM hσ g' = g := scalarMultiplier_inverse_test hσ hσpos g
  have hA := fixedParameterDensityCasimirTest_fixedParameterProductTestCLM I hclass a ha c
    hρ hj hσ hfactor χ' g'
  have hB := localScalarMultiplierCLM_fixedParameterProductTestCLM hρ hj hσ hfactor χ' g'
  rw [hχ'] at hA
  rw [hχ', hg'] at hB
  calc
    _ = T (fixedParameterProductTestCLM χ
        (fixedLieAlgebraDensityCasimirTest I hclass a ha c hσ g')) := (hχ _).symm
    _ = T (fixedParameterDensityCasimirTest I hclass a ha c hρ u) := congrArg T hA.symm
    _ = eigenvalue * T (localScalarMultiplierCLM hρ u) := heigen u
    _ = eigenvalue * T (fixedParameterProductTestCLM χ g) := congrArg (fun q => eigenvalue * T q) hB
    _ = _ := congrArg (eigenvalue * ·) (hχ g)

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 4500000 in
/-- A conjugation-invariant Casimir eigen-distribution has a normalized
    slice factor satisfying the fixed Lie algebra radial eigen-equation. -/
theorem exists_normalizedExponentialSlice_radialCasimir_eigen
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    {D : Test →ₗ[ℂ] ℂ} (hD : IsConjugationInvariantDistribution I D) (eigenvalue : ℂ)
    (heigen : ∀ f, D (leftCasimirTestAction I hclass f) = eigenvalue * D f) :
    let d := Module.finrank ℝ Orbit(a)
    let k : (Fin d → ℝ) ≃L[ℝ] Orbit(a) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
    ∃ (e : PartialDiffeomorph 𝓘(ℝ, Params(a)) I Params(a) G ∞)
      (L : Params(a) ≃L[ℝ] E) (r : ℝ) (U : Opens Fixed(a)),
      let Ω := localCoordinateDomain I a e.toOpenPartialHomeomorph
      let ρ := fixedExponentialSliceDensity I a L
      let σ (z : Fixed(a)) := ρ (0, z)
      0 ∈ e.source ∧ e.target ⊆ (extChartAt I a).source ∧
      EqOn (fixedExponentialConjugationSlice I a) e e.source ∧ 0 < r ∧ 0 ∈ U ∧
      ∃ (hρ : ContDiffOn ℝ ∞ ρ Ω) (hpos : ∀ p ∈ Ω, 0 < ρ p)
        (hσ : ContDiffOn ℝ ∞ σ U) (hσpos : ∀ z ∈ U, 0 < σ z)
        (J : 𝓓(productTestDomain U (openIntervalBox d (-r) r), ℝ) →L[ℝ] 𝓓(Ω, ℝ))
        (S : 𝓓'(U, ℂ)),
        (∀ f z t, J f (k t, z) = f (z, t)) ∧
        (∀ f, normalizedConjugationCoordinateDistribution I a e.toOpenPartialHomeomorph
          e.contMDiffOn_invFun hD hρ hpos (J f) = S (productFiberIntegralTest volume f)) ∧
        ∀ g, S (fixedLieAlgebraRadialCasimirTest I hclass a ha
          (Module.finBasis ℝ (realAdjointFixedSubalgebra I a)) hσ hσpos g) = eigenvalue * S g := by
  dsimp only
  obtain ⟨e, L, r, U₀, h₀, hx, hφ, hr, hU₀, hρ, hpos, J₀, S₀, hJ₀, hS₀⟩ :=
    exists_normalizedExponentialConjugationFactor I hclass a ha hD
  let e₀ := e.toOpenPartialHomeomorph
  let Ω := localCoordinateDomain I a e₀
  let ρ := fixedExponentialSliceDensity I a L
  let σ (z : Fixed(a)) := ρ (0, z)
  let d := Module.finrank ℝ Orbit(a)
  let k : (Fin d → ℝ) ≃L[ℝ] Orbit(a) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  let Box := openIntervalBox d (-r) r
  let Q : Opens Orbit(a) := ⟨k.symm ⁻¹' (Box : Set (Fin d → ℝ)), Box.isOpen.preimage k.symm.continuous⟩
  have hQ : k ⁻¹' (Q : Set Orbit(a)) = Box := by
    ext t
    simp [Q]
  have hBox₀ : (0 : Fin d → ℝ) ∈ Box :=
    mem_openIntervalBox.mpr fun _ => ⟨neg_neg_of_pos hr, hr⟩
  have hQ₀ : (0 : Orbit(a)) ∈ Q := by
    change k.symm 0 ∈ Box
    rw [map_zero]
    exact hBox₀
  have hProduct₀ : productTestDomain Q U₀ ≤ Ω := by
    intro p hp
    let zt := (p.2, k.symm p.1)
    have hzt : zt ∈ productTestDomain U₀ Box := ⟨hp.2, hp.1⟩
    obtain ⟨g, hgs, hgc, hgd, _, hg₀⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) ((productTestDomain U₀ Box).isOpen.mem_nhds hzt)
    let g₀ : 𝓓(productTestDomain U₀ Box, ℝ) := ⟨g, hgd, hgc, hgs⟩
    have h := hJ₀ g₀ p.2 (k.symm p.1)
    rw [k.apply_symm_apply] at h
    have hne : J₀ g₀ p ≠ 0 := by
      change J₀ g₀ (p.1, p.2) ≠ 0
      rw [h]
      exact hg₀.trans_ne one_ne_zero
    exact (J₀ g₀).tsupport_subset (subset_tsupport _ hne)
  let c := Module.finBasis ℝ (realAdjointFixedSubalgebra I a)
  obtain ⟨V, hVo, hV₀, hRad⟩ :=
    exists_eval_normalizedExponentialChart_fixedParameterDensityCasimir I hclass a ha e₀
      e.contMDiffOn_toFun e.contMDiffOn_invFun hx hφ L hD c hρ hpos
  let U := U₀ ⊓ (⟨V, hVo⟩ : Opens Fixed(a))
  have hU₁ : (0 : Fixed(a)) ∈ U := ⟨hU₀, hV₀⟩
  let P := productTestDomain Q U
  have hP₀ : P ≤ Ω := fun _ h => hProduct₀ ⟨h.1, h.2.1⟩
  have hPV : (P : Set Params(a)) ⊆ univ ×ˢ V := fun p hp => ⟨mem_univ _, hp.2.2⟩
  have hσ : ContDiffOn ℝ ∞ σ U :=
    hρ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => hP₀ ⟨hQ₀, hz⟩)
  have hσpos (z : Fixed(a)) (hz : z ∈ U) : 0 < σ z := hpos (0, z) (hP₀ ⟨hQ₀, hz⟩)
  have hdiv (X : 𝔤) : HasZeroWeightedDivergence Ω ρ (coordinateConjugationField I e₀ X) :=
    fun p hp => hasZeroWeightedDivergence_rightCoordinateDensity I e₀ e.contMDiffOn_toFun e.contMDiffOn_invFun
      (contMDiff_fixedExponentialConjugationSlice I a) hφ L
      (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hclass) X p hp.1
  let A (x : Orbit(a)) := boundarylessExponential (G := G) I x.val
  let B (z : Fixed(a)) := translatedCentralizerExponential I a z
  have hA : ContMDiff 𝓘(ℝ, Orbit(a)) I ∞ A :=
    (contMDiff_boundarylessExponential (G := G) I).comp (Orbit(a)).subtypeL.contDiff.contMDiff
  have hφ' : EqOn e₀ (fun p : Params(a) => A p.1 * B p.2 * (A p.1)⁻¹) e₀.source := hφ.symm
  obtain ⟨J, S, hJ, hS⟩ := exists_normalizedConjugationSliceFactor I a e₀
    e.contMDiffOn_toFun e.contMDiffOn_invFun hx hD hρ hpos hdiv A hA B hφ'
    k (by linarith : -r < r) hQ U hP₀
  refine ⟨e, L, r, U, h₀, hx, hφ, hr, hU₁, hρ, hpos, hσ, hσpos, J, S, hJ, hS, ?_⟩
  let j (p : Orbit(a)) := ρ (p, 0) / ρ (0, 0)
  have hj : ContDiffOn ℝ ∞ j Q := by
    have h : ContDiffOn ℝ ∞ (fun x : Orbit(a) => ρ (x, 0)) Q :=
      hρ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x hx' => hP₀ ⟨hx', hU₁⟩)
    exact h.div_const _
  have hρ₀ : 0 < ρ (0, 0) := hσpos 0 hU₁
  have hjpos (p : Orbit(a)) (hp : p ∈ Q) : 0 < j p := div_pos (hpos (p, 0) (hP₀ ⟨hp, hU₁⟩)) hρ₀
  have hfactor : EqOn ρ (fun p => j p.1 * σ p.2) P := by
    intro p _
    have hj₀ := fixedExponentialSliceDensity_factor I hclass a ha L p.1 0
    change ρ (p.1, 0) = |(exponentialOrbitCoordinateDerivative I a ha p.1).det| * ρ (0, 0) at hj₀
    have hj₁ : j p.1 = |(exponentialOrbitCoordinateDerivative I a ha p.1).det| := by
      change ρ (p.1, 0) / ρ (0, 0) = _
      rw [hj₀, mul_div_cancel_right₀ _ hρ₀.ne']
    change ρ p = j p.1 * σ p.2
    rw [hj₁]
    exact fixedExponentialSliceDensity_factor I hclass a ha L p.1 p.2
  obtain ⟨χ₀, _, hχ₀⟩ := exists_normalized_smoothTest (V := Box) volume hBox₀
  let χ : 𝓓(Q, ℝ) := openLinearTestPullbackCLM k.symm rfl χ₀
  have hχk (t : Fin d → ℝ) : χ (k t) = χ₀ t := by
    rw [show χ (k t) = χ₀ (k.symm (k t)) from openLinearTestPullbackCLM_apply k.symm rfl χ₀ (k t),
      k.symm_apply_apply]
  let T₀ := normalizedConjugationCoordinateDistribution I a e₀ e.contMDiffOn_invFun hD hρ hpos
  let T := restrictOpenDistribution hP₀ T₀
  let m : 𝓓(P, ℝ) →L[ℝ] 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ
  have hm (u : 𝓓(P, ℝ)) : (m u : Params(a) → ℝ) = u := by simp [m, hP₀]
  have hχ (g : 𝓓(U, ℝ)) : T (fixedParameterProductTestCLM χ g) = S g := by
    let v := fixedParameterProductTestCLM g χ₀
    have hJv : m (fixedParameterProductTestCLM χ g) = J v := by
      ext p
      have h := hJ v p.2 (k.symm p.1)
      rw [k.apply_symm_apply] at h
      change (m (fixedParameterProductTestCLM χ g) : Params(a) → ℝ) p = J v (p.1, p.2)
      rw [hm, h, fixedParameterProductTestCLM_apply]
      simp only [v, fixedParameterProductTestCLM_apply]
      have hχp := hχk (k.symm p.1)
      rw [k.apply_symm_apply] at hχp
      rw [hχp, mul_comm]
    have hv : productFiberIntegralTest volume v = g := by
      ext z
      rw [productFiberIntegralTest_apply]
      simp only [v, fixedParameterProductTestCLM_apply]
      rw [integral_const_mul, hχ₀, mul_one]
    change T₀ (m (fixedParameterProductTestCLM χ g)) = S g
    rw [hJv, hS, hv]
  have heigenP (u : 𝓓(P, ℝ)) : T (fixedParameterDensityCasimirTest I hclass a ha c (hρ.mono hP₀) u) =
      eigenvalue * T (localScalarMultiplierCLM (hρ.mono hP₀) u) := by
    have h := hRad hP₀ hPV u
    let f := ofRealLocalCoordinates I a e₀ e.contMDiffOn_invFun (m u)
    have hMul : m (localScalarMultiplierCLM (hρ.mono hP₀) u) =
        localScalarMultiplierCLM hρ (m u) := by
      ext p
      change (m (localScalarMultiplierCLM (hρ.mono hP₀) u) : Params(a) → ℝ) p = _
      rw [hm, localScalarMultiplierCLM_apply, localScalarMultiplierCLM_apply]
      exact congrArg (· * ρ p) (congrFun (hm u).symm p)
    have hf : T (localScalarMultiplierCLM (hρ.mono hP₀) u) = D f := by
      change T₀ (m (localScalarMultiplierCLM (hρ.mono hP₀) u)) = D f
      rw [hMul]
      exact localDensityNormalizedDistribution_eval_mul hρ hpos
        (complexDistributionRealTests (hD.1.localCoordinatesCLM I a e₀ e.contMDiffOn_invFun)) (m u)
    exact h.trans ((heigen f).trans (congrArg (eigenvalue * ·) hf.symm))
  exact eval_fixedLieAlgebraRadialCasimir_of_productFactor I hclass a ha c
    (hρ.mono hP₀) hj hjpos hσ hσpos hfactor T S χ hχ eigenvalue heigenP

end Langlands.Archimedean
