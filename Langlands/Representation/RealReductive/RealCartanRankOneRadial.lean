import Langlands.Representation.RealReductive.RealCartanRankOneOrbitFactor
import Langlands.Representation.Archimedean.RankOneNullQuadraticEquation
import Langlands.Representation.Archimedean.HarishChandraExponentialWeightedSliceEigen

/-! # The constant quadratic eigen-equation at a real Cartan wall -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.Archimedean

/-- A slice neighborhood of the origin contains a positive null box over an
open product neighborhood of the origin in the quotient. -/
theorem exists_rankOneNullOrbitBox {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] (A : (Z × (Fin 3 → ℝ)) ≃L[ℝ] E)
    {Ω : Opens E} (hΩ : (0 : E) ∈ Ω) :
    ∃ (U : Opens Z) (V : Opens ℝ) (l r : ℝ), 0 ∈ U ∧ 0 ∈ V ∧ 0 < l ∧ l < r ∧
      productTestDomain (productTestDomain U V) (openIntervalBox 2 l r) ≤
        chartSource (rankOneNullOrbitChart A Ω) := by
  let e := rankOneNullOrbitChart A Ω
  let v : Z × (Fin 3 → ℝ) := (0, ![1,-1,1])
  have h : Continuous (fun t : ℝ => A (t • v)) := by fun_prop
  have hn : (fun t : ℝ => A (t • v)) ⁻¹' (Ω : Set E) ∈ 𝓝 (0 : ℝ) :=
    h.continuousAt.preimage_mem_nhds (Ω.isOpen.mem_nhds (by simpa using hΩ))
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let t := s / 2
  have ht : 0 < t := half_pos hs
  have hΩt : A (t • v) ∈ Ω := hsub (show t ∈ Metric.ball 0 s by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hs)
  let p : (Z × ℝ) × (Fin 2 → ℝ) := ((0,0), fun _ => t)
  have hp : p ∈ e.source := by
    refine (mem_rankOneNullOrbitChart_source A Ω p).mpr ⟨ht, ?_⟩
    have he : e p = A (t • v) := by
      change A (0, ![t, (0 - t ^ 2) / t, t]) = A (t • v)
      congr 1
      ext i
      · simp [v]
      · fin_cases i <;> simp [v, sq]
        rw [neg_div, mul_div_cancel_right₀ _ ht.ne']
    rwa [he]
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp e.open_source p hp
  let a := min d t / 2
  have ha : 0 < a := half_pos (lt_min hd ht)
  have had : a < d := (half_lt_self (lt_min hd ht)).trans_le (min_le_left _ _)
  have hat : a < t := (half_lt_self (lt_min hd ht)).trans_le (min_le_right _ _)
  refine ⟨⟨Metric.ball 0 d, Metric.isOpen_ball⟩, ⟨Metric.ball 0 d, Metric.isOpen_ball⟩,
    t - a, t + a, Metric.mem_ball_self hd, Metric.mem_ball_self hd, sub_pos.mpr hat,
    by linarith, ?_⟩
  rintro ⟨⟨z,q⟩,w⟩ hw
  apply hball
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
  refine ⟨⟨hw.1.1, hw.1.2⟩, ?_⟩
  rw [dist_eq_norm, pi_norm_lt_iff hd]
  intro i
  change ‖w i - t‖ < d
  rw [Real.norm_eq_abs, abs_lt]
  obtain ⟨h₁,h₂⟩ := mem_openIntervalBox.mp hw.2 i
  constructor <;> linarith

end Langlands.Archimedean

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "HC" => IsHarishChandraClass (G := G) I
local notation "IsSplit(" a ")" => IsCompl (LinearMap.range (conjugationDifference I a))
  (LinearMap.ker (conjugationDifference I a))

private abbrev fixedTangentModule (a : G) : Submodule ℝ R.lieAlgebra :=
  (realAdjointFixedSubalgebra I a).toSubmodule

local notation "K(" a ")" => fixedTangentModule (R := R) a

namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "Coord(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)
local notation "C(" hc ")" => (rankOneExponentialSliceCentralForm (α := α) b hc)
local notation "hC(" hc "," ha ")" => (P.rankOneExponentialSliceCentralForm_nondegenerate hh hα hb hc ha)
local notation "c(" hc ")" => (P.rankOneExponentialSlicePairing hh hα hb hc)
local notation "B(" hc ")" => (harishChandraFixedInvariantForm I hc (b : G))
local notation "hB(" hc "," ha ")" => (harishChandraFixedInvariantForm_nondegenerate I hc (b : G) ha)

/-- The factor on the common Cartan kernel and the quadratic invariant, with
its radial equation for the eigenvalue of the weighted slice. -/
def IsRankOneExponentialSliceRadialFactor (hc : HC) (ha : IsSplit((b : G)))
    {Ω : Opens K((b : G))} (D : 𝓓'(Ω, ℂ)) (ev : ℂ)
    {W : Opens (Z × ℝ)} {l r : ℝ}
    (hbox : productTestDomain W (openIntervalBox 2 l r) ≤
      chartSource (P.rankOneExponentialSliceOrbitChart hh hα hb hc ha Ω))
    (S : 𝓓'(W, ℂ)) : Prop :=
  (∀ f, jacobianNormalizedOpenChartDistribution (contDiffOn_rankOneNullOrbitChart (Coord(hc, ha)) Ω)
    ((contDiff_rankOneNullOrbitChart_symm (Coord(hc, ha)) Ω).contDiffOn)
    ((rankOneNullOrbitModel Z).trans (Coord(hc, ha))) hbox
    (rankOneNullOrbitChart_target_subset (Coord(hc, ha)) Ω) D f =
      S (productFiberIntegralTest volume f)) ∧
  ∀ g, S ((2 * c(hc))⁻¹ • rankOneRadialTransposeTest g +
    rankOneCentralLaplacianTest (C(hc)) (hC(hc, ha)) g) = ev * S g

set_option maxHeartbeats 1300000 in
/-- Descent of the constant quadratic eigen-equation on a prescribed positive orbit box. -/
theorem exists_rankOneExponentialSliceRadialFactor_on_box (hc : HC) (ha : IsSplit((b : G)))
    {Ω : Opens K((b : G))} {D : 𝓓'(Ω, ℂ)} {ev : ℂ}
    (hD : IsExponentialSliceQuadraticEigenDistribution I hc (b : G) ha D ev)
    {W : Opens (Z × ℝ)} {l r : ℝ} (hl : 0 < l) (hlr : l < r)
    (hbox : productTestDomain W (openIntervalBox 2 l r) ≤
      chartSource (P.rankOneExponentialSliceOrbitChart hh hα hb hc ha Ω)) :
    ∃ S : 𝓓'(W, ℂ), P.IsRankOneExponentialSliceRadialFactor hh hα hb hc ha D ev hbox S := by
  obtain ⟨S, hS⟩ := P.exists_rankOneExponentialSliceOrbitFactor hh hα hb hc ha hD.1 hlr hbox
  refine ⟨S, hS, ?_⟩
  intro g
  obtain ⟨η, ζ, hm⟩ := exists_rankOneNullOrbitProfiles_mass_one hl hlr
  have hs : HasRankOneNullQuadraticSplitting (C(hc)) (hC(hc, ha)) (Coord(hc, ha))
      (B(hc)) (hB(hc, ha)) (2 * c(hc))⁻¹ :=
    P.bilinFormLaplacian_rankOneExponentialSlice hh hα hb hc ha
  have hd := eval_rankOneNullProductTest_laplacian_sub_central (C(hc)) (hC(hc, ha))
    (Coord(hc, ha)) (B(hc)) (hB(hc, ha)) hbox hS η ζ hs hl hlr.le hm g
  have he (f : 𝓓(Ω, ℝ)) :
      D (bilinFormLaplacianTestCLM (B(hc)) (hB(hc, ha)) (Module.finBasis ℝ K((b : G))) f) =
        ev * D f := DFunLike.congr_fun hD.2 f
  have ht := eval_rankOneNullProductTest (Coord(hc, ha)) hbox hS η ζ hl hlr.le hm
  rw [map_sub, he, ht, ht] at hd
  rw [map_add, ← hd, sub_add_cancel]

set_option maxHeartbeats 1000000 in
/-- Every weighted quadratic eigendistribution near the wall admits such a factor
on a product neighborhood of the origin in the quotient. -/
theorem exists_rankOneExponentialSliceRadialFactor (hc : HC) (ha : IsSplit((b : G)))
    {Ω : Opens K((b : G))} (hΩ : 0 ∈ Ω) {D : 𝓓'(Ω, ℂ)} {ev : ℂ}
    (hD : IsExponentialSliceQuadraticEigenDistribution I hc (b : G) ha D ev) :
    ∃ (U : Opens Z) (V : Opens ℝ) (l r : ℝ), 0 ∈ U ∧ 0 ∈ V ∧ 0 < l ∧ l < r ∧
      ∃ (hbox : productTestDomain (productTestDomain U V) (openIntervalBox 2 l r) ≤
        chartSource (P.rankOneExponentialSliceOrbitChart hh hα hb hc ha Ω))
        (S : 𝓓'(productTestDomain U V, ℂ)),
        P.IsRankOneExponentialSliceRadialFactor hh hα hb hc ha D ev hbox S := by
  obtain ⟨U, V, l, r, hU, hV, hl, hlr, hbox⟩ := exists_rankOneNullOrbitBox (Coord(hc, ha)) hΩ
  exact ⟨U, V, l, r, hU, hV, hl, hlr, hbox,
    P.exists_rankOneExponentialSliceRadialFactor_on_box hh hα hb hc ha hD hl hlr hbox⟩

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
