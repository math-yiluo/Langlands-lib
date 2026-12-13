import Langlands.Representation.RealReductive.ChamberCoefficientExpansion
import Langlands.Representation.RealReductive.ChamberFaceHolomorphicJets
import Langlands.Representation.RealReductive.ChamberFaceJointPolynomialSeries

/-! # Joint face expansions for centre-finite, compact-bifinite functions -/

noncomputable section

open Set MvPolynomial
open scoped Classical ContDiff Manifold
open Langlands.Analysis

namespace Langlands.RealReductive.ParabolicPair

open CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I : Type u} [Fintype I] (S : Set P.simpleRestrictedRoots)

local instance coefficientFaceNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance coefficientFaceNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance coefficientFaceExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "Δ" => P.simpleRestrictedRoots
local notation "Comp" => (Sᶜ : Set Δ)
local notation "Axes" => I ⊕ Δ
local notation "Joint" => I ⊕ S
local notation "K" => R.maximalCompact × R.maximalCompact
local notation "point[" k "," H "]" => ((k.1 : G) * (P.splitPartExp H : G) * (k.2 : G))

variable (hmin : P.IsMinimal) (e : Module.Basis I ℝ P.centralSplitRange)

local notation "L" => P.chamberLogarithmicCoordinates hmin e
local notation "D" => P.chamberFaceJointDirection S L

/-- Center for a face tube at `y`, one unit beyond the required active depth. -/
def chamberFaceBasepoint (y : Comp → ℝ) : Axes → ℝ :=
  Sum.elim 0 (fun j => if h : j ∈ S then -P.chamberFaceDepth - 1 else y ⟨j, h⟩)

set_option maxHeartbeats 1000000 in
/-- At each nonpositive complementary coordinate, the scalar logarithmic jets give
an absolute expansion in the central and active coordinates with the chamber degree
bound and exact fibers at regular complementary coordinates. On compact sets in
a common neighborhood the series has a summable majorant for each deep argument. -/
theorem exists_coefficientFaceLogarithmicExpansionWithBounds {f : G → ℂ}
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {E₀ : CoefficientExpansion P K}
    (hE₀ : E₀.IsChamberExpansion f) (hlead : E₀.HasFiniteLeadingExponents)
    (k : K) (y : Comp → ℝ) (hy : ∀ j, y j ≤ 0) :
    ∃ (W : Set (Comp → ℝ)) (r : S → ℝ) (p : (Joint → ℂ) → (Comp → ℝ) → MvPolynomial Joint ℂ),
      IsOpen W ∧ y ∈ W ∧ (∀ i, r i ≤ 0) ∧ (∀ θ z, (p θ z).totalDegree ≤ E₀.degreeBound) ∧
      (∀ z ∈ W, (∀ j, z j ≤ 0) → {θ | p θ z ≠ 0} ⊆ affineLogarithmicWeight D '' E₀.exponents) ∧
      (∀ z ∈ W, (∀ j, z j < 0) → ∀ θ x,
        HasSum (fun ν : {ν // affineLogarithmicWeight D ν = θ} =>
          E₀.term ν.val k (D x + P.chamberFaceOffset S L z))
          (logarithmicPolynomialTerm (p θ z) θ x)) ∧
      (∀ z ∈ W, (∀ j, z j ≤ 0) → ∀ x, (∀ i, x (Sum.inr i) < r i) →
        Summable (fun θ => ‖logarithmicPolynomialTerm (p θ z) θ x‖) ∧
        HasSum (fun θ => logarithmicPolynomialTerm (p θ z) θ x)
          (f (point[k, D x + P.chamberFaceOffset S L z]))) ∧
      HasNormalLogarithmicPolynomialBounds (W ∩ {z | ∀ j, z j ≤ 0}) r p := by
  have hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := by
    obtain ⟨V, d, w, hw, hs, hd, hc⟩ := hz
    exact hw ▸ hs w
  let : FiniteDimensional ℂ (compactTranslateSpace R f) := hK
  let J := ULift.{u} (Fin (Module.finrank ℂ (compactTranslateSpace R f)))
  let c : Module.Basis J ℂ (compactTranslateSpace R f) :=
    (Module.finBasis ℂ (compactTranslateSpace R f)).reindex Equiv.ulift.symm
  obtain ⟨N, A, hA, ⟨F, hF, hFr⟩, hcontinuation⟩ :=
    P.exists_holomorphic_chamberAndFaceLogarithmicJets hmin e hf c hR hz hK
  let s : S → ℝ := fun _ => -P.chamberFaceDepth - 1
  let a : Axes → ℝ := P.chamberFaceBasepoint S y
  have hs (i : S) : s i < -P.chamberFaceDepth := sub_lt_self _ zero_lt_one
  have ha (j : Δ) (hj : j ∈ S) : a (Sum.inr j) < -P.chamberFaceDepth := by
    simp [a, chamberFaceBasepoint, hj]
  have hn (j : Δ) (hj : j ∉ S) : a (Sum.inr j) ≤ 0 := by
    simpa [a, chamberFaceBasepoint, hj] using hy ⟨j, hj⟩
  obtain ⟨δ, hδ, H, hH, hHr⟩ := hcontinuation S a ha hn
  have hdiff : DifferentiableOn ℂ F (P.complexLogarithmicChamber I) :=
    fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  have hFr' (x : Axes → ℝ) (hx : realCoordinateInclusion x ∈ P.complexLogarithmicChamber I) :
      F (realCoordinateInclusion x) = P.chamberLogarithmicJets hmin e hf c N x :=
    hFr x (fun j => by simpa only [realCoordinateInclusion_apply, Complex.ofReal_re] using
      P.mem_complexLogarithmicChamber.mp hx j)
  have heq := P.eqOn_chamberFaceOverlap hδ ha hn hdiff hH hFr' hHr
  let F' := holomorphicSolutionContinuationOf hF hH heq
  have hlog := P.hasChamberFaceLogarithmicSeriesOn_of_continuation S hδ ha hn
    (fun i => (hA i).continuousOn.mono P.unitPolydisc_subset_radialRootRegularDomain) F' hs
  have hpoly := P.hasChamberFacePolynomialSeriesOn_of_logarithmicSeriesOn S hlog
    (compactTranslateJetEvaluation c N)
  have hagree (X : P.splitPart) (hx : realCoordinateInclusion (L X) ∈ P.chamberFaceGermTube S a δ) :
      compactTranslateJetEvaluation c N k (F'.val.2 ⟨_, hx⟩) = f (point[k, X]) := by
    change compactTranslateJetEvaluation c N k (H (realCoordinateInclusion (L X))) = _
    rw [hHr _ hx, P.compactTranslateJetEvaluation_chamberLogarithmicJets hmin e hf c N X k]
  obtain ⟨r, p, hr, hD, hS, hFiber, hSum, hmaj⟩ :=
    P.exists_chamberFaceJointPolynomialSeriesWithBounds S hmin e hE₀ hlead
    (fun i => (hs i).le.trans (neg_nonpos.mpr P.chamberFaceDepth_pos.le)) hpoly k hagree
  have hyW : y ∈ P.chamberFaceRealComplementaryDomain S a δ := by
    intro j
    have hj : j.val ∉ S := j.property
    refine ⟨?_, ?_⟩
    · change (realCoordinateInclusion y j).re < 1
      rw [realCoordinateInclusion_apply, Complex.ofReal_re]
      exact (hy j).trans_lt zero_lt_one
    · have ha' : a (Sum.inr j.val) = y j := by simp [a, chamberFaceBasepoint, hj]
      rw [Sum.elim_inr, ha', realCoordinateInclusion_apply]
      exact Metric.mem_ball_self hδ
  have hW : IsOpen (P.chamberFaceRealComplementaryDomain S a δ) := by
    apply (P.isOpen_chamberFaceParameterDomain S a δ).preimage
      (f := fun z : Comp → ℝ => Sum.elim (0 : I → ℂ) (realCoordinateInclusion z))
    refine continuous_pi fun i => ?_
    cases i with
    | inl i => exact continuous_const
    | inr j => exact (continuous_apply j).comp realCoordinateInclusion.continuous
  exact ⟨_, r, p, hW, hyW, fun i => (hr i).trans ((hs i).le.trans
    (neg_nonpos.mpr P.chamberFaceDepth_pos.le)), hD, hS, hFiber, hSum,
    hmaj (fun _ hC hc => ⟨hC, hc⟩)⟩

set_option maxHeartbeats 1000000 in
/-- At each nonpositive complementary coordinate, the scalar logarithmic jets give
an absolute expansion in the central and active coordinates with the chamber degree
bound and exact fibers at regular complementary coordinates. -/
theorem exists_coefficientFaceLogarithmicExpansion {f : G → ℂ}
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {E₀ : CoefficientExpansion P K}
    (hE₀ : E₀.IsChamberExpansion f) (hlead : E₀.HasFiniteLeadingExponents)
    (k : K) (y : Comp → ℝ) (hy : ∀ j, y j ≤ 0) :
    ∃ (r : S → ℝ) (p : (Joint → ℂ) → MvPolynomial Joint ℂ),
      (∀ i, r i ≤ 0) ∧ (∀ θ, (p θ).totalDegree ≤ E₀.degreeBound) ∧
      {θ | p θ ≠ 0} ⊆ affineLogarithmicWeight D '' E₀.exponents ∧
      ((∀ j, y j < 0) → ∀ θ x,
        HasSum (fun ν : {ν // affineLogarithmicWeight D ν = θ} =>
          E₀.term ν.val k (D x + P.chamberFaceOffset S L y))
          (logarithmicPolynomialTerm (p θ) θ x)) ∧
      ∀ x, (∀ i, x (Sum.inr i) < r i) →
        Summable (fun θ => ‖logarithmicPolynomialTerm (p θ) θ x‖) ∧
        HasSum (fun θ => logarithmicPolynomialTerm (p θ) θ x)
          (f (point[k, D x + P.chamberFaceOffset S L y])) := by
  obtain ⟨W, r, p, _, hyW, hr, hD, hS, hFiber, hSum, _⟩ :=
    P.exists_coefficientFaceLogarithmicExpansionWithBounds S hmin e hR hz hK hE₀ hlead k y hy
  exact ⟨r, fun θ => p θ y, hr, fun θ => hD θ y, hS y hyW hy, hFiber y hyW, hSum y hyW hy⟩

end Langlands.RealReductive.ParabolicPair
