import Langlands.Representation.RealReductive.RealCartanRankOneRayDensity
import Langlands.Representation.RealReductive.SchmidCartanRadialMatching

/-! # The Schmid numerator from group Casimir matching -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive

variable {W : Type*} [Fintype W]

section Wall
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  (rate : W → ℝ) (weight : W → Y →ₗ[ℝ] ℂ)

/-- The exponential sum on a normal ray of complex scale `u`, divided by
that scale to account for the simple zero of the Weyl denominator. -/
def schmidCartanRaySum (coeff : W → ℂ) (u : ℂ) (x : Y × ℝ) : ℂ :=
  ∑ w, (u⁻¹ * coeff w) * Complex.exp (weight w x.1 + u * (rate w * x.2 : ℝ))

omit [FiniteDimensional ℝ Y] in
private theorem raySum_eq (coeff : W → ℂ) (u : ℂ) :
    schmidCartanRaySum rate weight coeff u =
      schmidCartanWallFormula rate weight coeff (fun _ => 1) 1 u := by
  funext p
  simp only [schmidCartanRaySum, schmidCartanWallFormula, one_mul]

theorem contDiff_schmidCartanRaySum (coeff : W → ℂ) (u : ℂ) :
    ContDiff ℝ ∞ (schmidCartanRaySum rate weight coeff u) := by
  rw [raySum_eq]
  exact contDiff_schmidCartanWallFormula rate weight coeff contDiff_const 1 u

theorem rankOneWallDerivative_mul_raySum (coeff : W → ℂ) {u : ℂ} (hu : u ≠ 0)
    {m : Y × ℝ → ℂ} (hm : ContDiff ℝ ∞ m) (z : Y) (hz : rankOneWallDerivative m z = 0) :
    rankOneWallDerivative (fun x => m x * schmidCartanRaySum rate weight coeff u x) z =
      m (z,0) * schmidCartanNormalDerivative rate weight coeff z := by
  have hd {f : Y × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
      DifferentiableAt ℝ (fun t : ℝ => f (z,t)) 0 :=
    (hf.differentiable (by simp) _).comp 0
      (show DifferentiableAt ℝ (fun t : ℝ => (z,t)) 0 by fun_prop)
  have he := (hd hm).hasDerivAt.mul (hd (contDiff_schmidCartanRaySum rate weight coeff u)).hasDerivAt
  have heq : rankOneWallDerivative (fun x => m x * schmidCartanRaySum rate weight coeff u x) z =
      rankOneWallDerivative m z * schmidCartanRaySum rate weight coeff u (z,0) +
      m (z,0) * rankOneWallDerivative (schmidCartanRaySum rate weight coeff u) z := he.deriv
  rw [heq, hz, zero_mul, zero_add, raySum_eq,
    rankOneWallDerivative_schmidCartanWallFormula _ _ _ contDiff_const _ hu, one_mul]

omit [Fintype W] in
private theorem analyticAt_wallMode (w : W) (t : ℝ) (z : Y) :
    AnalyticAt ℝ (fun y => Complex.exp (weight w y + (rate w * t : ℝ))) z := by
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
    (((weight w).toContinuousLinearMap.analyticAt z).add analyticAt_const)

theorem schmidSplitCartanExpansion_eq_numerator_of_germ
    {E : Type*} (weyl : Finset W) (positive : Finset E) (root : W → E) (sign : W → ℂ)
    (s : Equiv.Perm W) (hs : Function.Involutive s) (coeff : W → ℂ)
    (hsrate : ∀ w, rate (s w) = -rate w) (hregular : ∀ w, rate w ≠ 0)
    (hside : ∀ w ∈ weyl, root w ∈ positive ↔ rate w < 0)
    (hpair : ∀ j k, weight k = weight j ↔ k = j ∨ k = s j)
    (hboundary : ∀ᶠ z in 𝓝 (0 : Y), schmidCartanNormalDerivative rate weight coeff z =
      schmidCartanNormalDerivative rate weight (fun w => if w ∈ weyl then sign w else 0) z)
    (hgrowth : ∀ᶠ z in 𝓝 (0 : Y), ∃ (C : ℝ) (n : ℕ), ∀ᶠ t : ℝ in atTop,
      ‖schmidSplitCartanExpansion rate (fun w y => weight w y) coeff z t‖ ≤ C * t ^ n)
    (x : Y) (t : ℝ) :
    schmidSplitCartanExpansion rate (fun w y => weight w y) coeff x t =
      schmidSplitCartanNumerator weyl positive root sign
        (fun w => weight w x + (rate w * t : ℝ))
        (fun w => weight (s w) x + (rate (s w) * t : ℝ)) := by
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp (hboundary.and hgrowth)
  have h := schmidSplitCartanExpansion_eq_numerator_of_normalDerivative weyl positive root sign
    s hs rate weight coeff hsrate hregular hside hpair ho ⟨0,hz⟩ (fun _ hx => (hU hx).1)
    (fun z => (hU z.property).2)
  let f (z : Y) := schmidSplitCartanExpansion rate (fun w y => weight w y) coeff z t
  let g (z : Y) := schmidSplitCartanNumerator weyl positive root sign
    (fun w => weight w z + (rate w * t : ℝ))
    (fun w => weight (s w) z + (rate (s w) * t : ℝ))
  have hf (z : Y) : AnalyticAt ℝ f z := by
    unfold f schmidSplitCartanExpansion
    exact Finset.analyticAt_fun_sum _ fun w _ => analyticAt_const.mul (analyticAt_wallMode rate weight w t z)
  have hg (z : Y) : AnalyticAt ℝ g z := by
    unfold g schmidSplitCartanNumerator
    refine Finset.analyticAt_fun_sum _ fun w _ => analyticAt_const.mul ?_
    by_cases hw : root w ∈ positive
    · simp only [hw, ite_true]
      exact analyticAt_wallMode rate weight w t z
    · simp only [hw, ite_false]
      exact (analyticAt_wallMode rate weight (s w) t z).neg
  have he : f =ᶠ[𝓝 (0 : Y)] g := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact h ⟨y,hy⟩ t
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ) (f := f) (g := g)
    (fun z _ => hf z) (fun z _ => hg z) he) x

end Wall
namespace RealReductiveGroup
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

local notation "𝓘R" => 𝓘(ℝ, R.lieAlgebra)
local notation "HC" => IsHarishChandraClass (G := G) 𝓘R
local notation "IsSplit(" a ")" => IsCompl (LinearMap.range (conjugationDifference 𝓘R a))
  (LinearMap.ker (conjugationDifference 𝓘R a))
variable [T2Space G]
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "a₀" => (b : G)

set_option maxHeartbeats 1500000 in
include hh hα hb in
/-- The split exponential sum is determined by the compact Weyl formula,
Casimir matching and polynomial growth. The smooth multipliers have the same nonzero value
and zero first normal derivative at the wall. -/
theorem schmidSplitCartanExpansion_eq_numerator_of_casimir
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hc : HC) (ha : IsSplit(a₀)) (μ : Measure G) [μ.IsHaarMeasure]
    {D : ManifoldTestFunction 𝓘R G →ₗ[ℂ] ℂ} {ev : ℂ}
    (hD : IsHarishChandraCasimirEigenDistribution 𝓘R hc D ev)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn 𝓘R μ D {g | IsHarishChandraRegular 𝓘R g} θ)
    (hclass : ∀ x y, IsConj x y → θ x = θ y)
    (rate : W → ℝ) (weight : W → Z →ₗ[ℝ] ℂ)
    {E : Type*} (weyl : Finset W) (positive : Finset E) (root : W → E) (sign : W → ℂ)
    (s : Equiv.Perm W) (hs : Function.Involutive s) (coeff : W → ℂ)
    (hsrate : ∀ w, rate (s w) = -rate w) (hregular : ∀ w, rate w ≠ 0)
    (hside : ∀ w ∈ weyl, root w ∈ positive ↔ rate w < 0)
    (hpair : ∀ j k, weight k = weight j ↔ k = j ∨ k = s j)
    {u : ℂ} (hu : u ≠ 0) {m n : Z × ℝ → ℂ} (hm : ContDiff ℝ ∞ m) (hn : ContDiff ℝ ∞ n)
    (hwall : ∀ᶠ z in 𝓝 (0 : Z), m (z,0) ≠ 0 ∧ m (z,0) = n (z,0) ∧
      rankOneWallDerivative m z = 0 ∧ rankOneWallDerivative n z = 0)
    (hray : P.HasCartanRayNumerators b θ (m * schmidCartanRaySum rate weight coeff 1)
      (n * schmidCartanRaySum rate weight (fun w => if w ∈ weyl then sign w else 0) u))
    (hgrowth : ∀ᶠ z in 𝓝 (0 : Z), ∃ (C : ℝ) (k : ℕ), ∀ᶠ t : ℝ in atTop,
      ‖schmidSplitCartanExpansion rate (fun w y => weight w y) coeff z t‖ ≤ C * t ^ k)
    (x : Z) (t : ℝ) :
    schmidSplitCartanExpansion rate (fun w y => weight w y) coeff x t =
      schmidSplitCartanNumerator weyl positive root sign
        (fun w => weight w x + (rate w * t : ℝ))
        (fun w => weight (s w) x + (rate (s w) * t : ℝ)) := by
  refine schmidSplitCartanExpansion_eq_numerator_of_germ rate weight weyl positive root sign
    s hs coeff hsrate hregular hside hpair ?_ hgrowth x t
  have hd := P.eventually_rankOneWallDerivative_eq_of_casimir hh hα hb hc ha μ hD hθ hclass
    (hm.mul (contDiff_schmidCartanRaySum _ _ _ _)) (hn.mul (contDiff_schmidCartanRaySum _ _ _ _)) hray
  filter_upwards [hd, hwall] with z hz hw
  rw [rankOneWallDerivative_mul_raySum _ _ _ one_ne_zero hm z hw.2.2.1,
    rankOneWallDerivative_mul_raySum _ _ _ hu hn z hw.2.2.2, ← hw.2.1] at hz
  exact mul_left_cancel₀ hw.1 hz

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
