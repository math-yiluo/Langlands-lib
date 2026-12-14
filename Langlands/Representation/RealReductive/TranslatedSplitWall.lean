import Langlands.Representation.RealReductive.CartanWallCoefficientProjection
import Langlands.Representation.RealReductive.RhoCoverRegularNumerator

/-! # Translation of the split Cartan expansion along a positive tube -/

open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
  (Λ : h →ₗ[ℝ] ℂ)
local notation "ν" => R.cartanSliceForm h Λ
local notation "rate" => P.wallNormalRate ν
local notation "partner" => P.wallPartner hα

variable {X : (R.cartanSliceSubalgebra h)}
  (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X) (C : WeightBasis (R.cartanSliceSubalgebra h))
  {Y : (R.cartanSliceSubalgebra (P.inverseCayleyCartan (And.left hh)))}
  (B' : SortedWeightBasis (R.cartanSliceSubalgebra (P.inverseCayleyCartan (And.left hh))) Y)
  (C' : WeightBasis (R.cartanSliceSubalgebra (P.inverseCayleyCartan (And.left hh))))

/-- The coefficient of an inverse Weyl index in the regular split expansion,
extended by zero from the negative normal rates. -/
def splitWallCoefficient (b : R.cartanSubgroup h) (c : W → ℂ) (w : W) : ℂ :=
  if rate w < 0 then
    (Complex.I * rankOneWallDerivative (P.splitWallDenominator B b (C.rho X)) 0 /
      rankOneWallDerivative (P.compactWallDenominator hh B' b (C'.rho Y)) 0) *
      (c w - c (partner w))
  else 0

set_option maxHeartbeats 1500000 in
theorem basedExpansion_of_matchedWallCoefficients
    (hr : ∀ i : ReflectionRoot H, (ν i.coroot).im = 0)
    {θ : G → ℂ} {c : W → ℂ}
    (hc : P.HasMatchedWallCoefficients hh hα Λ b θ B C B' C' c) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      R.HasBasedCartanExpansion B C b θ (fun w : W => w.val.symm ν)
        (P.splitWallChart (z,t)) (P.splitWallCoefficient hh hα Λ B C B' C' b c) := by
  obtain ⟨r, hr', he⟩ := Metric.eventually_nhds_iff_ball.mp hc.2
  filter_upwards [Metric.ball_mem_nhds (0 : Z) hr'] with z hz
  intro t ht
  have hm : P.splitWallChart (z,t) ∈ P.splitWallTube r := ⟨(z,t), ⟨hz,ht⟩, rfl⟩
  unfold HasBasedCartanExpansion
  filter_upwards [(P.isOpen_splitWallTube r).mem_nhds hm] with x hx
  obtain ⟨⟨y,s⟩,hy,rfl⟩ := hx
  rw [← R.cartanChamberDenominator_eq_slice B C b hh]
  refine (he y hy.1 s hy.2).trans ?_
  rw [negativeWallSum, Finset.sum_filter, Finset.mul_sum, schmidCartanWallExpansion]
  refine Finset.sum_congr rfl fun w _ => ?_
  have heq : R.cartanSliceRestrictForm h (w.val.symm ν) (P.splitWallChart (y,s)) =
      wallOrbitWeight α ν w y + (rate w * s : ℝ) := P.splitWallChart_rate hh hα ν hr w y s
  rw [heq, splitWallCoefficient]
  split_ifs <;> simp only [mul_assoc, mul_zero, zero_mul]

variable {F : HilbertRepresentation.{v,w} G} [FiniteDimensional ℂ F.Space]
  {J : Type i} [Fintype J] (e : Module.Basis J ℂ F.Space) (wt : J → h →ₗ[ℝ] ℂ)
  {Λ₀ : (R.cartanSliceSubalgebra h) →ₗ[ℂ] ℂ}

include hb in
set_option maxHeartbeats 2000000 in
/-- Translate the expansion on an entire positive tube, retaining its original
Weyl indices even when target exponents agree. -/
theorem translatedSplitWallExpansion
    (h₀ : R.zeroGroup = ⊤) (hk : (b : G) ∈ R.maximalCompact) (hX : IsRealRegular H X)
    (hr : ∀ i : ReflectionRoot H, (ν i.coroot).im = 0)
    {θ : R.zeroGroup → ℂ} {Θ : G → ℂ} {a : R.envelopingCenter} {c : W → ℂ}
    (hc : P.HasMatchedWallCoefficients hh hα Λ b (θ ∘ (R.fullSliceEquiv h₀).symm) B C B' C' c)
    (hderiv : IsLocalTensorCharacterDerivative F θ a Θ)
    (hclass : ∀ g, R.IsRegular g → IsConjugationInvariantNear (θ ∘ (R.fullSliceEquiv h₀).symm) g)
    (hwt : ∀ (y : h) i, F.action (R.cartanSlice h y) (e i) = Complex.exp (wt i y) • e i)
    (hs : IsUniqueWallShift W Λ₀ ν (fun i => R.cartanSliceForm h (wt i)))
    (ha : R.cartanSliceParameterCharacter hh.1 Λ₀ a = 1)
    (hselect : ∀ (w : W) i,
      R.cartanSliceParameterCharacter hh.1 (w.val.symm ν + R.cartanSliceForm h (wt i)) ≠
        R.cartanSliceParameterCharacter hh.1 Λ₀ →
      R.cartanSliceParameterCharacter hh.1 (w.val.symm ν + R.cartanSliceForm h (wt i)) a = 0) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      R.HasBasedCartanExpansion B C b Θ (fun w : W => w.val.symm Λ₀) (P.splitWallChart (z,t))
        (fun w => P.splitWallCoefficient hh hα Λ B C B' C' b c w *
          R.wallShiftFactor (F := F) b e wt hs w) := by
  obtain ⟨r, hp, hreg⟩ := P.exists_regular_splitWallTube hh hb hk h₀ B
  filter_upwards [P.basedExpansion_of_matchedWallCoefficients hh hα Λ B C B' C' hr hc,
    Metric.ball_mem_nhds (0 : Z) hp] with z hz hball
  intro t ht
  have hg := hreg (P.splitWallChart (z,t)) ⟨(z,t), ⟨hball,ht⟩, rfl⟩
  exact R.basedCartanExpansion_of_uniqueWallShift B C b e wt h₀ hh.1 hX hg hderiv (hclass _ hg)
    _ (hz t ht) hwt hs ha hselect

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
