import Langlands.Covering.KazhdanPatterson.KPWeightedChartContinuation
import Langlands.Analysis.Meromorphic.FiniteProfileContinuation
import Langlands.Analysis.Meromorphic.BanachCircleDivision

/-! # Continuity of finite weighted chart profiles in compact jet norms -/

noncomputable section

open Function Metric Set TopologicalSpace
open Langlands.Analysis Langlands.Global
open scoped BigOperators Classical ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson

variable {K : Type*} [Field K] {ι J : Type*} [Fintype ι] [Fintype J]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "W" => ℝ × ℝ
local notation "Q" => (ι → W) × Z
local notation "Jet[" L "," m "]" => compactTestJetSpace (F := ℂ) L m

/-- Take the compactly supported jet in the right translation variable
of a weighted chart amplitude. -/
def kpWeightedChartJetAmplitude (L : Compacts X) (m : ℕ) {A : Q × X → ℂ}
    (hA : ContDiff ℝ ∞ A)
    (hL : ∀ q, EqOn (fun x => A (q, x)) 0 (L : Set X)ᶜ) (q : Q) : Jet[L, m] :=
  compactTestJetSlice L m (s := univ) (hA.contDiffOn) (fun p _ => hL p) q

@[simp]
theorem compactTestJetEval_kpWeightedChartJetAmplitude (L : Compacts X) (m : ℕ)
    {A : Q × X → ℂ} (hA : ContDiff ℝ ∞ A)
    (hL : ∀ q, EqOn (fun x => A (q, x)) 0 (L : Set X)ᶜ) (q : Q) (x : X) :
    compactTestJetEval L m x (kpWeightedChartJetAmplitude L m hA hL q) = A (q, x) :=
  compactTestJetEval_slice L m _ _ (mem_univ q) x

private theorem contDiff_kpWeightedChartJetAmplitude (L : Compacts X) (m : ℕ)
    {A : Q × X → ℂ} (hA : ContDiff ℝ ∞ A)
    (hL : ∀ q, EqOn (fun x => A (q, x)) 0 (L : Set X)ᶜ) :
    ContDiff ℝ ∞ (kpWeightedChartJetAmplitude L m hA hL) :=
  contDiffOn_univ.mp
    (contDiffOn_compactTestJetSlice L m isOpen_univ hA.contDiffOn (fun q _ => hL q))

variable [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z]

private theorem differentiableOn_kpWeightedChartJetAmplitude (L : Compacts X) (m : ℕ)
    {A : Q × X → ℂ} (hA : ContDiff ℝ ∞ A)
    (hL : ∀ q, EqOn (fun x => A (q, x)) 0 (L : Set X)ᶜ)
    {U : Set Z} (hU : IsOpen U) (y : ι → W)
    (hAz : ∀ x, DifferentiableOn ℂ (fun z => A ((y, z), x)) U) :
    DifferentiableOn ℂ (fun z => kpWeightedChartJetAmplitude L m hA hL (y, z)) U := by
  let f (z : Z) := kpWeightedChartJetAmplitude L m hA hL (y, z)
  have hr : Differentiable ℝ f :=
    ((contDiff_kpWeightedChartJetAmplitude L m hA hL).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_iff_restrictScalars ℝ (hr z)]
  let D := fderiv ℝ f z
  have hD (c : ℂ) (v : Z) : D (c • v) = c • D v := by
    apply compactTestJetEval_separates L m
    intro x
    let e := compactTestJetEval (F := ℂ) L m x
    have hc : DifferentiableAt ℂ (fun t => e (f t)) z := by
      simpa only [e, f, compactTestJetEval_kpWeightedChartJetAmplitude] using
        (hAz x z hz).differentiableAt (hU.mem_nhds hz)
    have hcomp := ((e.restrictScalars ℝ).hasFDerivAt.comp z (hr z).hasFDerivAt).fderiv
    change fderiv ℝ (fun t => e (f t)) z = (e.restrictScalars ℝ).comp D at hcomp
    rw [hc.fderiv_restrictScalars ℝ] at hcomp
    have hv (w : Z) : e (D w) = fderiv ℂ (fun t => e (f t)) z w :=
      (congrArg (fun M : Z →L[ℝ] ℂ => M w) hcomp).symm
    change e (D (c • v)) = e (c • D v)
    rw [e.map_smul, hv (c • v), hv v, (fderiv ℂ (fun t => e (f t)) z).map_smul]
  exact ⟨{ toFun := D, map_add' := D.map_add, map_smul' := hD, cont := D.continuous }, rfl⟩

/-- A family with meromorphic point evaluations that is a finite sum of
weighted chart profiles on the convergence patch is continuous in the
compact jet norm on the common regular part of the parameter ball. -/
theorem continuousOn_of_kpWeightedChartJetProfiles [FiniteDimensional ℝ Z]
    (L : Compacts X) (m : ℕ) (v : ι → ArchimedeanPlaceIndex K) (u : ι → Z → ℂ)
    (hu : ∀ i, Differentiable ℂ (u i))
    {z₀ : Z} {R : ℝ} {C D : Set Z} (hC : IsOpen C) (hCsub : C ⊆ ball z₀ R)
    (hne : C.Nonempty) (hpos : ∀ i z, z ∈ C → 0 < (u i z).re)
    (A : J → Q × X → ℂ) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hL : ∀ j q, EqOn (fun x => A j (q, x)) 0 (L : Set X)ᶜ)
    (hAz : ∀ j y x, DifferentiableOn ℂ (fun z => A j ((y, z), x)) (ball z₀ R))
    (F : Z → Jet[L, m]) (hF : ∀ x, Meromorphic.IsMeromorphicOn 𝓘(ℂ, Z)
      (fun z => compactTestJetEval L m x (F z)) D)
    (c : Z → J → ℂ)
    (hEq : ∀ z ∈ C ∩ D, ∀ x,
      compactTestJetEval L m x (F z) =
        ∑ j, c z j * kpWeightedChartIntegral v (fun i => u i z) (fun y => A j ((y, z), x))) :
    ContinuousOn F (ball z₀ R ∩ D) := by
  let U := ball z₀ R
  let T (j : J) := kpWeightedChartJetAmplitude L m (hA j) (hL j)
  have hT (j : J) : ContDiff ℝ ∞ (T j) := contDiff_kpWeightedChartJetAmplitude L m _ _
  have hTz (j : J) (y : ι → W) : DifferentiableOn ℂ (fun z => T j (y, z)) U :=
    differentiableOn_kpWeightedChartJetAmplitude L m _ _ isOpen_ball y (hAz j y)
  have hprofiles (j : J) := exists_differentiableOn_cleared_kpWeightedChartIntegral v u hu
    hC hCsub hne hpos (hT j) (hTz j)
  choose d p hd hd0 hp hEqP using hprofiles
  let e (x : X) := compactTestJetEval (F := ℂ) L m x
  have hsep := compactTestJetEval_separates (F := ℂ) L m
  have he (j : J) (z : Z) (hz : z ∈ C) (x : X) :
      e x (p j z) = d j z * kpWeightedChartIntegral v (fun i => u i z)
        (fun y => A j ((y, z), x)) := by
    have hc : Continuous (fun a => T j (a, z)) :=
      (hT j).continuous.comp (continuous_id.prodMk continuous_const)
    rw [hEqP j z hz, map_smul, smul_eq_mul,
      map_kpWeightedChartIntegralSMul v (fun i => u i z) (fun i => hpos i z hz) hc (e x)]
    simp only [e, T, compactTestJetEval_kpWeightedChartJetAmplitude]
  have hspan (z : Z) (hz : z ∈ C ∩ D) :
      (fun x => e x (F z)) ∈ Submodule.span ℂ (range fun j => fun x => e x (p j z)) := by
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun j => c z j / d j z, ?_⟩
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hEq z hz x]
    apply Finset.sum_congr rfl
    intro j _
    rw [he j z hz.1 x, ← mul_assoc, div_mul_cancel₀ _ (hd0 j z hz.1)]
  have hD := (hF 0).1
  have hDd := (hF 0).2.1
  obtain ⟨b, hb, hbne, hBF⟩ := Meromorphic.exists_holomorphic_smul_of_finite_profiles
    e hsep F p isOpen_ball (convex_ball z₀ R).isPreconnected hD hDd hC hne hCsub hp hF hspan
  exact Meromorphic.continuousOn_of_holomorphic_smul e hsep
    isOpen_ball (convex_ball z₀ R).isPreconnected (isOpen_ball.inter hD) inter_subset_left
    hb hbne (fun x => (Meromorphic.isHolomorphicOn_iff_differentiableOn_scalar.mp
      (hF x).2.2.1).mono inter_subset_right) hBF.continuousOn

end Langlands.KazhdanPatterson
