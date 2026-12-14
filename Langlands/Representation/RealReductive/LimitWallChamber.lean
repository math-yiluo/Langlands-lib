import Langlands.Representation.RealReductive.CayleyWallWeylAction

/-! # Chamber dependence of the split wall formula -/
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

open Langlands.Algebra
open scoped TensorProduct
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "K" => R.cartanSliceSubalgebra k
local notation "ν(" a ")" => R.cartanSliceForm h (P.splitWallParameter hh a)

variable (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
  {Δ : Set ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}

open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance

include ht hα in
set_option maxHeartbeats 1500000 in
/-- A fixed compact root tests negativity on the entire space of imaginary parameters. -/
theorem exists_wallNormalRate_neg_test (w : W) :
    ∃ β : k →ₗ[ℝ] ℂ, R.IsRoot k β ∧ ∀ a : k →ₗ[ℝ] ℂ, (∀ X, (a X).re = 0) →
      (P.wallNormalRate ν(a) w < 0 ↔ β ∈ R.positiveRootsOfForm k a) := by
  have hw := (P.splitWallParameter_coroots hh ht).weyl
    (R.isSplitCartan_cartanSliceSubalgebra h hh.1) w⁻¹
  obtain ⟨β,hβ,he⟩ := hw _ _ (P.normalized_sliceCoroot hα)
  have hn := (compactCartanRootNegation R k ht β hβ).2
  refine ⟨-β,hn,fun a ha => ?_⟩
  have he' : P.wallNormalExponent ν(a) w = (R.compactCartanCorootEvaluation β a : ℂ) :=
    (he a).trans (R.compactCartanForm_corootElement ht hβ ha)
  have hp := div_pos (show (0 : ℝ) < 2 by norm_num) (rootPairing_self_pos R ht hβ)
  have hneg : R.rootPairing k a (-β) = -R.rootPairing k a β := by
    simp only [R.rootPairing_eq_im_apply_corootVector k ht.1, LinearMap.neg_apply, Complex.neg_im]
  change (P.wallNormalExponent ν(a) w).re < 0 ↔ R.IsRoot k (-β) ∧ 0 < R.rootPairing k a (-β)
  rw [he', Complex.ofReal_re, R.compactCartanCorootEvaluation_apply,
    hneg, neg_pos, and_iff_right hn]
  exact ⟨fun hm => lt_of_not_ge fun h => (mul_nonneg hp.le h).not_gt hm,
    fun hm => mul_neg_of_pos_of_neg hp hm⟩

include ht hα in
theorem wallNormalRate_neg_iff_two_rho (hΔ : R.IsPositiveSystem k Δ)
    {a : k →ₗ[ℝ] ℂ} (ha : ∀ X, (a X).re = 0) (hpos : R.positiveRootsOfForm k a = Δ) (w : W) :
    P.wallNormalRate ν(a) w < 0 ↔ P.wallNormalRate ν(2 • rho Δ) w < 0 := by
  obtain ⟨β,_,hβ⟩ := P.exists_wallNormalRate_neg_test hh hα ht w
  have hzero : R.IsDominant k Δ 0 := fun _ _ => by simp [rootPairing]
  have hr := (R.regular_shift_of_isDominant ht hΔ hzero (R.isStrictlyDominant_two_rho ht hΔ)).2
  rw [zero_add] at hr
  have hi (X : k) : ((2 • rho Δ) X).re = 0 := by
    rw [two_nsmul, LinearMap.add_apply, Complex.add_re, R.rho_re_eq_zero ht hΔ, add_zero]
  rw [hβ a ha, hβ _ hi, hpos, hr]

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]

/-- Compact coefficient depending only on the chosen chamber, parameter and logarithm. -/
def chamberWallCoefficient (lam : k →ₗ[ℝ] ℂ) (Δ : Set (k →ₗ[ℝ] ℂ)) (x : k) (w : W) : ℂ :=
  (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2) *
    P.wallActionSign hh ht w * Complex.exp ((P.wallCayleyRate hh ν(lam) w - rho Δ) x)

include hα in
set_option maxHeartbeats 1800000 in
theorem splitWallCoefficient_eq_chamber (hΔ : R.IsPositiveSystem k Δ) (hI : R.IsInnerType)
    {a : k →ₗ[ℝ] ℂ} (ha : ∀ X, (a X).re = 0) (hr : R.IsRegularParameter k a)
    (hpos : R.positiveRootsOfForm k a = Δ) (lam : k →ₗ[ℝ] ℂ) (x : k)
    {X : H} (B : SortedWeightBasis H X) (C : WeightBasis H)
    {Y : K} (B' : SortedWeightBasis K Y) (C' : WeightBasis K) :
    P.splitWallCoefficient hh hα (P.splitWallParameter hh a) B C B' C' b
      (P.limitWallCoefficient hh ht a lam Δ x) =
    P.splitWallCoefficient hh hα (P.splitWallParameter hh (2 • rho Δ)) B C B' C' b
      (P.chamberWallCoefficient hh ht lam Δ x) := by
  have hreg := (P.splitWallParameter_coroots hh ht).regular ht hr ha
  have hc : P.limitWallCoefficient hh ht a lam Δ x = P.chamberWallCoefficient hh ht lam Δ x := by
    funext w
    rw [limitWallCoefficient, P.wallWeylSign_eq hh ht hΔ hI hreg, chamberWallCoefficient]
  rw [hc]
  funext w
  unfold splitWallCoefficient
  exact if_congr (P.wallNormalRate_neg_iff_two_rho hh hα ht hΔ ha hpos w) rfl rfl

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup]
  [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {χ : R.splitComponent →* ℂˣ} {δ : HilbertRepresentation.{v,w} G} {Θ : G → ℂ}
  {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}

include hb in
set_option maxHeartbeats 2400000 in
/-- Split trace expansion with the chamber selected by twice the half sum.
No regular translating parameter occurs in the conclusion. -/
theorem exists_limitWallChamber [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    (hR : R.IsConnectedRealPoints) (hlim : R.IsLimitOfDiscreteSeries k lam Δ δ)
    (hΘ : IsLocalRegularTraceDensity δ χ μ Θ)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H) :
    ∃ (x Y : k) (D : R.CompactCartanSliceBasis k Y),
      R.exp (x : R.lieAlgebra) = (b : G) ∧ R.positiveRootsOf k Y = Δ ∧
      ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
        R.HasBasedCartanExpansion B C b Θ (fun w : W => w.val.symm ν(lam)) (P.splitWallChart (z,t))
          (P.splitWallCoefficient hh hα (P.splitWallParameter hh (2 • rho Δ)) B C D.basis
            D.toWeightBasis b (P.chamberWallCoefficient hh hlim.1 lam Δ x)) := by
  obtain ⟨mu,x,Y,D,hint,hdom,hreg,hx,hY,he⟩ :=
    P.exists_limitCayleyWall hh hα hb hR hlim hΘ B hX C
  refine ⟨x,Y,D,hx,hY,?_⟩
  have hi (X : k) : ((lam + mu) X).re = 0 := by
    rw [LinearMap.add_apply, Complex.add_re, IsHarishChandraParameter.re_eq_zero R hlim.1 hlim.2.1,
      R.re_eq_zero_of_isAnalyticallyIntegral hlim.1 hint, add_zero]
  have hp := R.positiveRootsOfForm_add_eq_of_dominant k hlim.1 hlim.2.2.1
    hlim.2.2.2.1 hdom hreg
  rw [P.splitWallCoefficient_eq_chamber hh hα hlim.1 hlim.2.2.1 R.isInnerType_of_connectedSpace
    hi hreg hp lam x B C D.basis D.toWeightBasis] at he
  exact he

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
