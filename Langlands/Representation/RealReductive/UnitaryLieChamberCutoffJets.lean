import Langlands.Analysis.FixedSupportTestSmoothness
import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffTransform
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Derivatives of the chamber cutoff transform -/

open Filter Function Langlands.Analysis MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator Topology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Dual" => A →L[ℝ] ℝ
local notation "Tests" => TestFunction (E := A) ⊤ ℂ ⊤
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

private local instance : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A

private def cutoffAmplitudeSupport (χ : ContDiffBump (0 : A)) : Compacts A :=
  ⟨Metric.closedBall 0 χ.rOut, isCompact_closedBall _ _⟩

private def cutoffAmplitudeFamily (χ : ContDiffBump (0 : A)) (φ : ℝ → ℂ) (a : A → ℂ)
    (q : Dual × A) : ℂ :=
  χ.toFun q.2 • (a q.2 * φ (q.1 q.2))

private theorem contDiff_cutoffAmplitudeFamily (χ : ContDiffBump (0 : A)) {φ : ℝ → ℂ}
    {a : A → ℂ} (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (cutoffAmplitudeFamily χ φ a) :=
  (χ.contDiff.comp contDiff_snd).smul ((ha.comp contDiff_snd).mul
    (hφ.comp (contDiff_fst.clm_apply contDiff_snd)))

private theorem cutoffAmplitudeFamily_zero (χ : ContDiffBump (0 : A)) (φ : ℝ → ℂ)
    (a : A → ℂ) (ℓ : Dual) (X : A) (hX : X ∉ (cutoffAmplitudeSupport χ : Set A)) :
    cutoffAmplitudeFamily χ φ a (ℓ, X) = 0 := by
  have hχ : χ.toFun X = 0 := by
    by_contra hn
    have hmem : X ∈ support χ.toFun := hn
    rw [χ.support_eq] at hmem
    exact hX (Metric.ball_subset_closedBall hmem)
  simp [cutoffAmplitudeFamily, hχ]

private def cutoffAmplitudeSlice (χ : ContDiffBump (0 : A)) {φ : ℝ → ℂ} {a : A → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (ℓ : Dual) :
    𝓓_{cutoffAmplitudeSupport χ}(A, ℂ) :=
  fixedSupportTestSlice (contDiff_cutoffAmplitudeFamily χ hφ ha)
    (cutoffAmplitudeFamily_zero χ φ a) ℓ

/-- Multiply a smooth amplitude and the scalar test pulled back through a
covector, then cut the product off with a bump on the matrix space. -/
def unitaryLieCutoffAmplitudeTest (χ : ContDiffBump (0 : A)) {φ : ℝ → ℂ} {a : A → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (ℓ : Dual) : Tests :=
  TestFunction.ofSupportedIn (subset_univ _) (cutoffAmplitudeSlice χ hφ ha ℓ)

@[simp]
theorem unitaryLieCutoffAmplitudeTest_apply (χ : ContDiffBump (0 : A)) {φ : ℝ → ℂ} {a : A → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (ℓ : Dual) (X : A) :
    unitaryLieCutoffAmplitudeTest χ hφ ha ℓ X = χ.toFun X • (a X * φ (ℓ X)) := rfl

private theorem contDiff_cutoffAmplitudePairing (T : Tests →L[ℂ] ℂ)
    (χ : ContDiffBump (0 : A)) {φ : ℝ → ℂ} {a : A → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun ℓ => T (unitaryLieCutoffAmplitudeTest χ hφ ha ℓ)) := by
  let inc : 𝓓_{cutoffAmplitudeSupport χ}(A, ℂ) →L[ℂ] Tests :=
    TestFunction.ofSupportedInCLM ℂ (subset_univ _)
  exact contDiff_fixedSupportTestPairing (contDiff_cutoffAmplitudeFamily χ hφ ha)
    (cutoffAmplitudeFamily_zero χ φ a) ((T ∘L inc).restrictScalars ℝ)

private theorem contDiff_covectorComplex (m : Dual) : ContDiff ℝ ∞ (fun X => (m X : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp m.contDiff

private theorem fderiv_cutoffAmplitudePairing_apply (T : Tests →L[ℂ] ℂ)
    (χ : ContDiffBump (0 : A)) {φ : ℝ → ℂ} {a : A → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) (ℓ m : Dual) :
    fderiv ℝ (fun k => T (unitaryLieCutoffAmplitudeTest χ hφ ha k)) ℓ m =
      T (unitaryLieCutoffAmplitudeTest χ (contDiff_infty_iff_deriv.mp hφ).2
        ((contDiff_covectorComplex m).mul ha) ℓ) := by
  let inc : 𝓓_{cutoffAmplitudeSupport χ}(A, ℂ) →L[ℂ] Tests :=
    TestFunction.ofSupportedInCLM ℂ (subset_univ _)
  let R := (T ∘L inc).restrictScalars ℝ
  let H := cutoffAmplitudeFamily χ φ a
  have hH : ContDiff ℝ ∞ H := contDiff_cutoffAmplitudeFamily χ hφ ha
  let hK := cutoffAmplitudeFamily_zero χ φ a
  let g := cutoffAmplitudeSlice χ (contDiff_infty_iff_deriv.mp hφ).2
    ((contDiff_covectorComplex m).mul ha) ℓ
  change fderiv ℝ (fun k => R (fixedSupportTestSlice hH hK k)) ℓ m = R g
  rw [(hasFDerivAt_fixedSupportTestPairing hH hK R ℓ).fderiv]
  apply fixedSupportTestPairingFDeriv_apply
  intro X
  have hline : HasDerivAt (fun t : ℝ => (ℓ + t • m, X)) (m, 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const m).const_add ℓ).prodMk (hasDerivAt_const _ _)
  have hD : HasFDerivAt H (fderiv ℝ H (ℓ, X)) (ℓ, X) :=
    (hH.differentiable (by simp) (ℓ, X)).hasFDerivAt
  have hd := hD.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hl : HasDerivAt (fun t : ℝ => ℓ X + t * m X) (m X) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (m X)).const_add (ℓ X)
  have hf : HasDerivAt φ (deriv φ (ℓ X)) (ℓ X + 0 * m X) := by
    simpa using ((contDiff_infty_iff_deriv.mp hφ).1 (ℓ X)).hasDerivAt
  have hφline := (((hf.scomp 0 hl).const_mul (a X)).const_smul (χ.toFun X))
  have hg : HasDerivAt (fun t : ℝ => H (ℓ + t • m, X)) (g X) 0 := by
    simpa [H, cutoffAmplitudeFamily, g, cutoffAmplitudeSlice, Function.comp_def, Pi.smul_def,
      Complex.real_smul, smul_eq_mul, mul_left_comm, mul_comm, mul_assoc] using hφline
  exact hg.unique hd

private theorem contDiff_iteratedScalarDeriv {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j φ) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hφ
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private theorem tsupport_iteratedScalarDeriv_subset (φ : ℝ → ℂ) (j : ℕ) :
    tsupport (iteratedDeriv j φ) ⊆ tsupport φ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private theorem contDiff_covectorProduct {j : ℕ} (v : Fin j → Dual) :
    ContDiff ℝ ∞ (fun X => ∏ i, (v i X : ℂ)) :=
  contDiff_prod fun i _ => contDiff_covectorComplex (v i)

private theorem iteratedFDeriv_cutoffAmplitudePairing (T : Tests →L[ℂ] ℂ)
    (χ : ContDiffBump (0 : A)) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (ℓ : Dual)
    (j : ℕ) (v : Fin j → Dual) :
    iteratedFDeriv ℝ j (fun k => T (unitaryLieCutoffAmplitudeTest χ hφ
      (contDiff_const (c := (1 : ℂ))) k)) ℓ v =
      T (unitaryLieCutoffAmplitudeTest χ (contDiff_iteratedScalarDeriv hφ j)
        (contDiff_covectorProduct v) ℓ) := by
  induction j generalizing ℓ with
  | zero =>
    rw [iteratedFDeriv_zero_apply v]
  | succ j ih =>
    have hs := contDiff_cutoffAmplitudePairing T χ hφ (a := fun _ => 1) contDiff_const
    have hj : (j : ℕ∞ω) < ∞ := ENat.natCast_lt_of_coe_top_le_withTop le_rfl j
    have hd := hs.differentiable_iteratedFDeriv hj ℓ
    rw [hd.iteratedFDeriv_succ_apply_left']
    rw [show (fun k => iteratedFDeriv ℝ j
      (fun l => T (unitaryLieCutoffAmplitudeTest χ hφ
        (contDiff_const (c := (1 : ℂ))) l)) k (Fin.tail v)) =
        fun k => T (unitaryLieCutoffAmplitudeTest χ (contDiff_iteratedScalarDeriv hφ j)
          (contDiff_covectorProduct (Fin.tail v)) k) from funext fun k => ih k (Fin.tail v)]
    rw [fderiv_cutoffAmplitudePairing_apply]
    congr 1
    ext X
    simp only [unitaryLieCutoffAmplitudeTest_apply, iteratedDeriv_succ, Fin.prod_univ_succ,
      Fin.tail]

private theorem cutoffAmplitude_eqOn (φ : ScalarTests) (χ : ContDiffBump (0 : A))
    (ℓ : Dual) (hχ : ∀ X ∈ unitaryLiePositiveCone p, ℓ X ∈ tsupport φ → χ.toFun X = 1)
    {a : A → ℂ} (ha : ContDiff ℝ ∞ a) (j : ℕ) :
    EqOn (unitaryLieCutoffAmplitudeTest χ (contDiff_iteratedScalarDeriv φ.contDiff j) ha ℓ)
      (fun X => a X * iteratedDeriv j φ (ℓ X)) (unitaryLiePositiveCone p) := by
  intro X hX
  change unitaryLieCutoffAmplitudeTest χ _ ha ℓ X = a X * iteratedDeriv j φ (ℓ X)
  rw [unitaryLieCutoffAmplitudeTest_apply]
  by_cases h : ℓ X ∈ tsupport φ
  · rw [hχ X hX h, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport (fun h' => h (tsupport_iteratedScalarDeriv_subset φ j h')),
      mul_zero, smul_zero]

/-- Every smooth amplitude times the pullback of a scalar derivative has a
compactly supported representative on the positive cone. -/
theorem exists_unitaryLieCutoffAmplitudeTest (φ : ScalarTests) (ℓ : Dual)
    (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) {a : A → ℂ} (ha : ContDiff ℝ ∞ a) (j : ℕ) :
    ∃ F : Tests, EqOn F (fun X => a X * iteratedDeriv j φ (ℓ X)) (unitaryLiePositiveCone p) := by
  obtain ⟨U, χ, _, hℓU, hχ⟩ := exists_unitaryLieChamberCutoffBump φ ℓ hℓ
  exact ⟨_, cutoffAmplitude_eqOn φ χ ℓ (hχ ℓ hℓU) ha j⟩

private theorem exists_locally_cutoffAmplitudePairing
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w)
    (hθ : θ ∈ unitaryLiePositiveAngles p) (φ : ScalarTests) (ℓ : Dual)
    (hℓ : ℓ ∈ unitaryLiePositiveDualCone p) :
    ∃ χ : ContDiffBump (0 : A),
      (∀ X ∈ unitaryLiePositiveCone p, ℓ X ∈ tsupport φ → χ.toFun X = 1) ∧
      unitaryLieChamberCutoffTransform μ w φ =ᶠ[𝓝 ℓ]
        fun k => unitaryLieChamberCollisionDistribution μ w
          (unitaryLieCutoffAmplitudeTest χ φ.contDiff (contDiff_const (c := (1 : ℂ))) k) := by
  obtain ⟨U, χ, hU, hℓU, hχ⟩ := exists_unitaryLieChamberCutoffBump φ ℓ hℓ
  refine ⟨χ, hχ ℓ hℓU, ?_⟩
  filter_upwards [hU.mem_nhds hℓU, (isOpen_unitaryLiePositiveDualCone p).mem_nhds hℓ] with k hk hkp
  apply unitaryLieChamberCutoffTransform_eq μ w hw hθ φ k hkp
  simpa only [iteratedDeriv_zero, one_mul] using
    (cutoffAmplitude_eqOn φ χ k (hχ k hk) (a := fun _ => 1) contDiff_const 0)

theorem contDiffOn_unitaryLieChamberCutoffTransform
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) :
    ContDiffOn ℝ ∞ (unitaryLieChamberCutoffTransform μ w φ) (unitaryLiePositiveDualCone p) := by
  intro ℓ hℓ
  obtain ⟨χ, _, he⟩ := exists_locally_cutoffAmplitudePairing μ w hw hθ φ ℓ hℓ
  exact (((contDiff_cutoffAmplitudePairing (unitaryLieChamberCollisionDistribution μ w) χ
    φ.contDiff (a := fun _ => 1) contDiff_const).contDiffAt).congr_of_eventuallyEq
      he).contDiffWithinAt

/-- A mixed derivative of the cutoff transform inserts one covector factor
per differentiation and applies the same number of derivatives to the
scalar test. Any representative on the positive cone gives the pairing. -/
theorem iteratedFDeriv_unitaryLieChamberCutoffTransform_eq
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : TorusAngles ι n} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (φ : ScalarTests) (ℓ : Dual) (hℓ : ℓ ∈ unitaryLiePositiveDualCone p)
    (j : ℕ) (v : Fin j → Dual) (F : Tests)
    (hF : EqOn F (fun X => (∏ i, (v i X : ℂ)) * iteratedDeriv j φ (ℓ X))
      (unitaryLiePositiveCone p)) :
    iteratedFDeriv ℝ j (unitaryLieChamberCutoffTransform μ w φ) ℓ v =
      unitaryLieChamberCollisionDistribution μ w F := by
  obtain ⟨χ, hχ, he⟩ := exists_locally_cutoffAmplitudePairing μ w hw hθ φ ℓ hℓ
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_cutoffAmplitudePairing]
  exact unitaryLieChamberCollisionDistribution_eq_of_eqOn_positiveCone μ w hw hθ
    ((cutoffAmplitude_eqOn φ χ ℓ hχ (contDiff_covectorProduct v) j).trans hF.symm)

end

end Langlands.RealReductive
