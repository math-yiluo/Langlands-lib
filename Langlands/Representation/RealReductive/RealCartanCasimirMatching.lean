import Langlands.Representation.RealReductive.RealCartanWallHalfDensity
import Langlands.Representation.RealReductive.DiscreteSeriesCasimirRepresentative
import Langlands.Representation.RealReductive.CompactCartanTensorComplements
import Langlands.Algebra.AdjointCentralizerBaseChange

/-! # Normal derivative matching for a Casimir representative -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Fixed(" a ")" => realAdjointFixedSubalgebra I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)

namespace RealCartanRootTriple

variable {R} {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "HC" => IsHarishChandraClass (G := G) I
local notation "IsSplit(" a ")" => IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))
local notation "Z" => rankOneRootKernel α
local notation "A(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)
local notation "V" => (Fin 3 → ℝ)
local notation "b₀" => ((b : R.zeroGroup) : G)
private abbrev matchingModule (a : G) : Submodule ℝ R.lieAlgebra := (Fixed(a)).toSubmodule
local notation "K" => matchingModule (R := R) b₀

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Filter Set MeasureTheory
open scoped _root_.Topology
open TopologicalSpace Langlands.HarmonicAnalysis
open scoped Distributions

open private Langlands.RealReductive.RealReductiveGroup.isSemisimple_of_eigenbasis from
  Langlands.Representation.RealReductive.CompactCartanTensorComplements
open private restrictOpen_quadraticEigen from
  Langlands.Representation.Archimedean.HarishChandraExponentialSliceFactorUniqueness

variable [T2Space G]

omit [T2Space G] in
include hh in
theorem isCompl_conjugationDifference_cartan {X₀ : R.cartanSliceSubalgebra h}
    (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X₀) (a : R.cartanSubgroup h) :
    IsSplit((a : G)) := by
  apply isCompl_conjugationDifference_of_adjoint_semisimple
  apply isSemisimple_of_baseChange (A := ℂ)
  exact Langlands.RealReductive.RealReductiveGroup.isSemisimple_of_eigenbasis
    (complexGroupAdjoint I (a : G)) B.b (R.cartanSliceAdjointEigenvalue B (a : G))
    (R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue hh.1
      (R.mem_cartanSubgroup.mp a.property) B)

/-- The weighted functions on the two rays have matching normal derivatives
whenever the regularized values are given by smooth functions on the rays. -/
def HasRankOneRayMatching (θ : G → ℂ) : Prop :=
  ∃ (hc : HC) (ha : IsSplit(b₀)) (L : (Orbit(b₀) × K) ≃L[ℝ] R.lieAlgebra) (Φ : G → ℂ),
    EqOn Φ θ R.regularSet ∧ ∀ F N : Z × ℝ → ℂ, ContDiff ℝ ∞ F → ContDiff ℝ ∞ N →
      (∀ᶠ p in 𝓝 (0 : Z × ℝ), p.2 ≠ 0 →
        Real.sqrt |p.2| • weightedSliceValue (R := R) b₀ L Φ
          (A(hc, ha) (p.1, rankOneCartanRay p.2)) =
          (if 0 < p.2 then F else N) (p.1, Real.sqrt |p.2|)) →
      ∀ᶠ z in 𝓝 (0 : Z), rankOneWallDerivative F z = rankOneWallDerivative N z

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3000000 in
theorem hasRankOneRayMatching_of_casimir {X₀ : R.cartanSliceSubalgebra h}
    (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X₀)
    {θ : G → ℂ} (hθ : R.HasRegularCasimirRepresentative θ) :
    P.HasRankOneRayMatching hh hα hb θ := by
  obtain ⟨μ, hμ, hc, D, ev, Φ, hD, hΦ, hclass, heq⟩ := hθ
  have ha := isCompl_conjugationDifference_cartan hh B b
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let m : Measure Z := Measure.addHaar
  let A₀ : (Z × V) ≃L[ℝ] K := A(hc, ha)
  let B₀ := (rankOneNullOrbitModel Z).trans A₀
  let ν := ((m.prod volume).prod volume).map B₀
  have hν : ν.IsAddHaarMeasure := B₀.isAddHaarMeasure_map _
  obtain ⟨L, Ω, S, hΩ, hS, hval⟩ := hD.exists_regularExponentialSliceIntegral I hc μ b₀ ha ν hΦ hclass
  refine ⟨hc, ha, L, Φ, heq, fun F N hF hN hray => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ X in 𝓝 0, X ∈ Ω from Ω.isOpen.mem_nhds hΩ).and
      (P.eventually_regular_rankOneExponentialSlice hh hα hb hc μ ha))
  let W : Opens K := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hW : W ≤ Ω := fun _ h => (hball h).1
  have hT := restrictOpen_quadraticEigen I hc b₀ hW hS
  refine P.eventually_rankOneWallDerivative_eq_of_cartanRay hh hα hb m hc ha L hclass
    (Metric.mem_ball_self hr : (0 : K) ∈ W) hT ?_ hF hN hray
  intro f hf
  let j : 𝓓(W, ℝ) →L[ℝ] 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ
  have hj : (j f : K → ℝ) = f := by simp [j, hW]
  have hsub : tsupport (j f) ⊆ regularExponentialSlice I b₀ := by
    rw [hj]
    intro X hX
    exact (hball (f.tsupport_subset hX)).2 (hf hX).2
  change S (j f) = _
  rw [hval (j f) hsub, hj]
  rfl

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
