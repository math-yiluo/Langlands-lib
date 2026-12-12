import Langlands.Representation.RealReductive.ChamberFaceCauchyExtension
import Langlands.Representation.RealReductive.ChamberHolomorphicJets
import Langlands.Representation.RealReductive.ChamberJetHolomorphicGerm

/-! # The common holomorphic chamber and face jets -/

noncomputable section

set_option autoImplicit false

open Filter Metric Set
open Langlands.Analysis
open scoped BigOperators ContDiff Manifold

namespace Langlands.RealReductive.ParabolicPair

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local instance faceHolomorphicJetNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance faceHolomorphicJetNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance faceHolomorphicJetExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "Δ" => P.simpleRestrictedRoots

/-- Continuation of real logarithmic data to a neighborhood of each
complementary point, with the central and deep active coordinates unrestricted. -/
def HasChamberFaceContinuation {I E : Type u} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (q : (I ⊕ Δ → ℝ) → E) : Prop :=
  ∀ (S : Set Δ) (a : I ⊕ Δ → ℝ),
    (∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth) →
    (∀ j ∉ S, a (Sum.inr j) ≤ 0) →
    ∃ δ > 0, ∃ F : (I ⊕ Δ → ℂ) → E,
      DifferentiableOn ℂ F (P.chamberFaceGermTube S a δ) ∧
      ∀ x : I ⊕ Δ → ℝ, realCoordinateInclusion x ∈ P.chamberFaceGermTube S a δ →
        F (realCoordinateInclusion x) = q x

variable (hP : P.IsMinimal) {I : Type u} [Fintype I] (e : Module.Basis I ℝ P.centralSplitRange)
  {f : G → ℂ} (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
  {J : Type u} [Fintype J] (c : Module.Basis J ℂ (compactTranslateSpace R f))

local notation "Axes" => I ⊕ Δ
local notation "Jets[" N "]" => BoundedSplitMonomial Axes N × J

private theorem exists_ball_chamberJetHolomorphicGerm (hR : R.IsInnerType)
    (hz : IsEnvelopingCenterFiniteFunction R f) (hK : IsKBifiniteFunction R f)
    (N : ℕ) (a : Axes → ℝ) :
    ∃ r > 0, ∃ g : (Axes → ℂ) → Jets[N] → ℂ,
      DifferentiableOn ℂ g (ball (realCoordinateInclusion a) r) ∧
      ∀ x : Axes → ℝ, realCoordinateInclusion x ∈ ball (realCoordinateInclusion a) r →
        g (realCoordinateInclusion x) = P.chamberLogarithmicJets hP e hf c N x := by
  let g := P.chamberJetHolomorphicGerm hf hR hz hK hP e c N a
  obtain ⟨r₁, hr₁, hg⟩ := Metric.eventually_nhds_iff_ball.mp
    (P.analyticAt_chamberJetHolomorphicGerm hf hR hz hK hP e c N a).eventually_analyticAt
  obtain ⟨r₂, hr₂, hgf⟩ := Metric.eventually_nhds_iff_ball.mp
    (P.chamberJetHolomorphicGerm_eventuallyEq hf hR hz hK hP e c N a)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, g, ?_, ?_⟩
  · intro z hz
    exact (hg z (ball_subset_ball (min_le_left _ _) hz)).differentiableAt.differentiableWithinAt
  · intro x hx
    refine hgf x ((dist_pi_lt_iff hr₂).mpr fun i => ?_)
    have h := (dist_pi_lt_iff hr₂).mp (ball_subset_ball (min_le_right _ _) hx) i
    simpa only [realCoordinateInclusion_apply, Complex.isometry_ofReal.dist_eq] using h

/-- A single logarithmic jet system supplies a holomorphic solution on the
chamber and continuations on the deep active tubes of all its faces. -/
theorem exists_holomorphic_chamberAndFaceLogarithmicJets (hR : R.IsInnerType)
    (hz : IsEnvelopingCenterFiniteFunction R f) (hK : IsKBifiniteFunction R f) :
    ∃ (N : ℕ) (A : Axes → (Δ → ℂ) → (Jets[N] → ℂ) →L[ℂ] Jets[N] → ℂ),
      (∀ i, DifferentiableOn ℂ (A i) P.radialRootRegularDomain) ∧
      (∃ F ∈ holomorphicSystemSolutions (fun i z => A i (fun j => Complex.exp (z (Sum.inr j))))
        (P.complexLogarithmicChamber I),
        ∀ x : Axes → ℝ, (∀ j : Δ, x (Sum.inr j) < 0) →
          F (realCoordinateInclusion x) = P.chamberLogarithmicJets hP e hf c N x) ∧
      P.HasChamberFaceContinuation (P.chamberLogarithmicJets hP e hf c N) := by
  obtain ⟨N, A, hA, hs⟩ := P.exists_chamberLogarithmicJetSystem_on hP e hf c subset_rfl hR hz
  refine ⟨N, A, hA, ?_, ?_⟩
  · let U := P.complexLogarithmicChamber I
    let Z (z : Axes → ℂ) : Δ → ℂ := fun j => Complex.exp (z (Sum.inr j))
    let B (i : Axes) := A i ∘ Z
    let q := P.chamberLogarithmicJets hP e hf c N
    have hZ : Differentiable ℂ Z := differentiable_pi.mpr fun j =>
      Complex.differentiable_exp.comp
        (ContinuousLinearMap.proj (Sum.inr j) : (Axes → ℂ) →L[ℂ] ℂ).differentiable
    have hmap : MapsTo Z U P.radialRootRegularDomain := by
      intro z hz
      apply P.unitPolydisc_subset_radialRootRegularDomain
      refine (pi_norm_lt_iff zero_lt_one).mpr fun j => ?_
      change ‖Complex.exp (z (Sum.inr j))‖ < 1
      rw [Complex.norm_exp, ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (P.mem_complexLogarithmicChamber.mp hz j)
    let a : Axes → ℝ := fun _ => -1
    have ha : realCoordinateInclusion a ∈ U := by simp [U, a]
    have hder (x : Axes → ℝ) (hx : realCoordinateInclusion x ∈ U) :
        HasFDerivAt q
          (((systemDerivative B (realCoordinateInclusion x) (q x)).restrictScalars ℝ).comp
            realCoordinateInclusion) x := by
      have hreal : ∀ j : Δ, x (Sum.inr j) < 0 := by simpa [U] using hx
      have heq : fderiv ℝ q x =
          ((systemDerivative B (realCoordinateInclusion x) (q x)).restrictScalars ℝ).comp
            realCoordinateInclusion := by
        apply ContinuousLinearMap.ext
        intro v
        simpa only [B, Z, Function.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', systemDerivative_apply,
          realCoordinateInclusion_apply, ← Complex.ofReal_exp, Complex.coe_smul] using hs x hreal v
      rw [← heq]
      exact ((P.contDiff_chamberLogarithmicJets hP e hf c N).differentiable (by simp) x).hasFDerivAt
    obtain ⟨F, hF, hreal⟩ := exists_holomorphicSystemSolution_of_real
      (P.isOpen_complexLogarithmicChamber I) (P.convex_complexLogarithmicChamber I)
      (fun i => (hA i).comp hZ.differentiableOn hmap) ha hder
    exact ⟨F, hF, fun x hx => hreal x (by simpa [U] using hx)⟩
  · intro S a ha hn
    obtain ⟨r, hr, g, hg, hgf⟩ := P.exists_ball_chamberJetHolomorphicGerm hP e hf c hR hz hK N a
    exact P.exists_differentiableOn_chamberFaceGermTube hr ha hn hA
      (P.analyticAt_chamberLogarithmicJets hf hR hz hK hP e c N) hs hg hgf

end Langlands.RealReductive.ParabolicPair
