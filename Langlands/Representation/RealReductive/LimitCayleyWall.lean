import Langlands.Representation.RealReductive.CayleyWallTensorPhase

/-! # Signed phases for the local split expansion of a limit -/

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
local notation "T" => P.inverseCayleyComplexEquiv (And.left hh)
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "eK" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra k) e𝔤
local notation "φ" => P.inverseCayleyWeyl (And.left hh)

/-- The compact form indexed by a split Weyl element. -/
def wallCayleyRate (Λ : H →ₗ[ℂ] ℂ) (w : W) : k →ₗ[ℝ] ℂ :=
  P.inverseCayleyForm hh.1 (R.cartanSliceRestrictForm h (w.val.symm Λ))

set_option maxHeartbeats 1700000 in
theorem wallCayleyRate_chart (Λ : h →ₗ[ℝ] ℂ) (w : W) :
    (P.wallCayleyRate hh (R.cartanSliceForm h Λ) w).comp (P.compactWallChart hh).toLinearMap =
      P.compactWallWeight hh Λ w := by
  let ν := R.cartanSliceForm h Λ
  let η := R.cartanSliceRestrictForm h (w.val.symm ν)
  let μ := R.cartanSliceForm k (P.inverseCayleyForm hh.1 Λ)
  let ψ := (φ w⁻¹).val μ
  have he : R.complexCartanForm (P.inverseCayleyForm hh.1 η) =
      ψ.comp (eK).toLinearEquiv.toLinearMap := by
    have hcomp : (R.complexCartanForm (P.inverseCayleyForm hh.1 η)).comp (T).toLinearEquiv.toLinearMap =
        (ψ.comp (eK).toLinearEquiv.toLinearMap).comp (T).toLinearEquiv.toLinearMap := by
      apply R.complexCartan_ext
      intro y
      exact (P.inverseCayleyForm_apply hh.1 η (R.complexCartanOne y)).trans
        ((R.complexCartanForm_one η y).trans
          (P.inverseCayleyWeyl_apply hh.1 Λ w⁻¹ (R.complexCartanOne y)).symm)
    ext1 x
    obtain ⟨z,rfl⟩ := (T).surjective x
    exact LinearMap.congr_fun hcomp z
  refine LinearMap.ext fun p => ?_
  let x := P.compactWallChart hh p
  change P.inverseCayleyForm hh.1 η x = R.cartanSliceRestrictForm k (((φ w)⁻¹).val μ) x
  rw [← map_inv]
  exact (R.complexCartanForm_one _ x).symm.trans (LinearMap.congr_fun he (R.complexCartanOne x))

set_option maxHeartbeats 1000000 in
theorem wallTensorPhase_eq (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (x : k) (w : W) :
    P.wallTensorPhase hh Λ₀ Λ₁ x w =
      Complex.exp (P.wallCayleyRate hh Λ₀ w x - P.wallCayleyRate hh Λ₁ w x) := by
  have he : wallShiftWeight Λ₀ Λ₁ w = R.cartanSliceRestrictForm h (w.val.symm Λ₀) -
      R.cartanSliceRestrictForm h (w.val.symm Λ₁) := by
    unfold wallShiftWeight
    rw [map_sub]
    rfl
  unfold wallTensorPhase wallCayleyRate
  rw [he, map_sub, LinearMap.sub_apply]

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
local notation "J" => R.compactWeylGroup k

/-- Sum of compact Weyl determinants in the fiber of the seed exponent. -/
def wallWeylSign (seed : k →ₗ[ℝ] ℂ) (w : W) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : J =>
    (discreteSeriesWeylRate ht seed j).comp (P.compactWallChart hh).toLinearMap =
      P.compactWallWeight hh (P.splitWallParameter hh seed) w), discreteSeriesWeylDet ht j

/-- The sign is indexed at the regular seed, the phase at the target. -/
def limitWallCoefficient (seed lam : k →ₗ[ℝ] ℂ) (Δ : Set (k →ₗ[ℝ] ℂ)) (x : k) (w : W) : ℂ :=
  (-1 : ℂ) ^ ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2) *
    P.wallWeylSign hh ht seed w * Complex.exp ((P.wallCayleyRate hh ν(lam) w - rho Δ) x)

private theorem phase_mul (a b u v r : ℂ) :
    a * b * Complex.exp (u - r) * Complex.exp (v - u) = a * b * Complex.exp (v - r) := by
  rw [mul_assoc, ← Complex.exp_add, show u - r + (v - u) = v - r by ring]

set_option maxHeartbeats 2300000 in
theorem discreteSeriesWallCoefficient_mul_phase (seed lam : k →ₗ[ℝ] ℂ)
    {Δ : Set (k →ₗ[ℝ] ℂ)} (hpos : R.positiveRootsOfForm k seed = Δ) (x : k) (w : W) :
    P.discreteSeriesWallCoefficient hh (P.splitWallParameter hh seed) ht seed x w *
      P.wallTensorPhase hh ν(lam) ν(seed) x w = P.limitWallCoefficient hh ht seed lam Δ x w := by
  rw [P.wallTensorPhase_eq, discreteSeriesWallCoefficient, limitWallCoefficient, wallWeylSign,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have he := (Finset.mem_filter.mp hj).2
  rw [← P.wallCayleyRate_chart] at he
  have hr : discreteSeriesWeylRate ht seed j = P.wallCayleyRate hh ν(seed) w := by
    ext1 y
    obtain ⟨p,rfl⟩ := (P.compactWallChart hh).surjective y
    exact LinearMap.congr_fun he p
  rw [discreteSeriesChamberCoefficient, hr, hpos, LinearMap.sub_apply, LinearMap.sub_apply]
  exact phase_mul _ _ _ _ _

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup]
  [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {χ : R.splitComponent →* ℂˣ} {δ : HilbertRepresentation.{v,w} G} {Θ : G → ℂ}
  {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  {Δ : Set ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}

include hb in
set_option maxHeartbeats 3200000 in
/-- The local trace density of a limit on the positive split tube, with
compact signed phases at the target, retaining the regular seed indexing. -/
theorem exists_limitCayleyWall [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    (hR : R.IsConnectedRealPoints) (hlim : R.IsLimitOfDiscreteSeries k lam Δ δ)
    (hΘ : IsLocalRegularTraceDensity δ χ μ Θ)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H) :
    ∃ (mu : k →ₗ[ℝ] ℂ) (x Y : k) (D : R.CompactCartanSliceBasis k Y),
      R.IsAnalyticallyIntegral k mu ∧ R.IsDominant k Δ mu ∧ R.IsRegularParameter k (lam + mu) ∧
      R.exp (x : R.lieAlgebra) = (b : G) ∧ R.positiveRootsOf k Y = Δ ∧
      ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
        R.HasBasedCartanExpansion B C b Θ (fun w : W => w.val.symm ν(lam)) (P.splitWallChart (z,t))
          (P.splitWallCoefficient hh hα (P.splitWallParameter hh (lam + mu)) B C D.basis D.toWeightBasis b
            (P.limitWallCoefficient hh hlim.1 (lam + mu) lam Δ x)) := by
  obtain ⟨mu,x,Y,D,F,n,e,wt,hu,hint,hdom,hreg,hx,hY,_,⟨ρ,d,hF⟩,hwt,he⟩ :=
    P.hasLimitSplitWallFormula hh hα hb hR hlim hΘ B hX C
  refine ⟨mu,x,Y,D,hint,hdom,hreg,hx,hY,?_⟩
  have hk : (b : G) ∈ R.maximalCompact := by
    rw [← hx]
    exact R.exp_mem_maximalCompact (hlim.1.2 x.property)
  let : FiniteDimensional ℂ F.Space :=
    FiniteDimensional.of_injective e.equivFun.toLinearMap e.equivFun.injective
  have hpos := R.positiveRootsOfForm_add_eq_of_dominant k hlim.1 hlim.2.2.1
    hlim.2.2.2.1 hdom hreg
  have hc : (fun w => P.discreteSeriesWallCoefficient hh (P.splitWallParameter hh (lam + mu))
      hlim.1 (lam + mu) x w * R.wallShiftFactor (F := F) b e wt hu w) =
      P.limitWallCoefficient hh hlim.1 (lam + mu) lam Δ x := by
    funext w
    exact (congrArg (_ * ·) (wallShiftFactor_eq_phase hF P hh hα hb hk x hx e wt hwt hu w)).trans
      (P.discreteSeriesWallCoefficient_mul_phase hh hlim.1 (lam + mu) lam hpos x w)
  rw [hc] at he
  exact he

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
