import Langlands.Representation.RealReductive.CartanChamberWallZero
import Langlands.Representation.RealReductive.CartanSliceNormalizedNumerator
import Langlands.Representation.RealReductive.RealCartanWallCharts
import Langlands.Representation.RealReductive.CartanSliceTraceExpansion

/-! # A regular tube extending along the whole split ray -/

set_option autoImplicit false
noncomputable section

open Filter Set Topology Langlands.Algebra.HarishChandra Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple

private theorem imaginary_phase {x a : ℂ} (ha : ‖a‖ = 1) (he : Complex.exp x = a) :
    x.re = 0 ∧ Complex.exp (x.im * Complex.I) = a := by
  have hr : x.re = 0 := (Real.exp_eq_one_iff (x := x.re)).mp (by rw [← Complex.norm_exp, he, ha])
  refine ⟨hr, ?_⟩
  have hx : x.im * Complex.I = x := Complex.ext (by simp [hr]) (by simp)
  rw [hx,he]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {α : h →ₗ[ℝ] ℂ}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable (P : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b) (hk : (b : G) ∈ R.maximalCompact)

local notation "Z" => rankOneRootKernel α

include hh hb hk in
private theorem eventually_avoid_root {β : h →ₗ[ℝ] ℂ} (hβ : R.IsCartanRoot h β) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, t ≠ 0 →
      Complex.exp (β (P.splitWallChart (z,t))) ≠ (R.cartanRootCharacter h β b : ℂ)⁻¹ := by
  let a := (R.cartanRootCharacter h β b : ℂ)⁻¹
  have ha : ‖a‖ = 1 := by
    unfold a
    rw [norm_inv]
    have he : ‖(R.cartanRootCharacter h β b : ℂ)‖ = 1 :=
      R.norm_cartanRootCharacter_compactPart β ⟨b.val, b.property, hk⟩
    rw [he, inv_one]
  by_cases hu : (R.cartanRootCharacter h β b : ℂ) = 1
  · refine Eventually.of_forall fun z t ht he => ?_
    have hr := (imaginary_phase ha he).1
    have hz : (α z.val).re = 0 := z.property
    have hn : (α (P.splitWallChart (z,t))).re ≠ 0 := by
      simp [splitWallChart_apply, Complex.real_smul, Complex.mul_re, hz, P.coroot_value, ht]
    rcases (hb β hβ).mp hu with rfl | rfl
    · exact hn hr
    · exact hn (by simpa using hr)
  · let f (z : Z) := Complex.exp ((β z.val).im * Complex.I)
    have hf : Continuous f := by
      have hc := β.continuous_of_finiteDimensional
      unfold f
      fun_prop
    have hn : f 0 ≠ a := by simp [f,a,hu]
    have hi := cartanRoot_im_eq_zero_of_mem_pSpace hh hβ P.coroot
      (R.mem_pSpace.mpr (congrArg Subtype.val P.daggerLie_coroot))
    filter_upwards [(hf.tendsto 0).eventually (eventually_ne_nhds hn)] with z hz
    intro t _ he
    apply hz
    simpa [f,splitWallChart_apply,Complex.real_smul,Complex.mul_im,hi] using
      (imaginary_phase ha he).2

/-- The tube of radius `r` on the positive side of a split wall. -/
def splitWallTube (r : ℝ) : Set h :=
  P.splitWallChart '' (Metric.ball (0 : Z) r ×ˢ Ioi (0 : ℝ))

theorem isOpen_splitWallTube (r : ℝ) : IsOpen (P.splitWallTube r) :=
  P.splitWallChart.toContinuousLinearEquiv.isOpenMap _ (Metric.isOpen_ball.prod isOpen_Ioi)

theorem isPreconnected_splitWallTube (r : ℝ) : IsPreconnected (P.splitWallTube r) :=
  ((convex_ball (0 : Z) r).isPreconnected.prod isPreconnected_Ioi).image _
    P.splitWallChart.toContinuousLinearEquiv.continuous.continuousOn

include hh hb hk in
/-- At a compact wall point one uniform transverse radius suffices for
regularity at every positive distance along the coroot. -/
theorem exists_regular_splitWallTube (h₀ : R.zeroGroup = ⊤)
    {X : R.cartanSliceSubalgebra h} (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ P.splitWallTube r, R.IsRegular ((b : G) * R.cartanSlice h x) := by
  have he := eventually_all.mpr fun i : B.NegativeLetterIndex =>
    P.eventually_avoid_root hh hb hk (R.isCartanRoot_sliceWeight B i)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨⟨z,t⟩,hp,rfl⟩
  let k : R.cartanCompactPart _ := ⟨b.val, b.property, hk⟩
  exact (R.isRegular_compact_slice_iff B k h₀ hh _).mpr fun i => hball z hp.1 i t (ne_of_gt hp.2)

open Langlands.Archimedean Langlands.Geometry.Manifold

local notation "H" => R.cartanSliceSubalgebra h
local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv h)
local notation "W" => rootReflectionGroup H

include hh hb hk in
set_option maxHeartbeats 1500000 in
/-- One coefficient family controls the numerator both near the wall and
arbitrarily far along the split ray, uniformly in the wall variable. -/
theorem exists_splitWallExpansion [T2Space G] (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    {X : R.cartanSliceSubalgebra h} (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X)
    (hX : IsRealRegular H X) (C : WeightBasis H)
    (θ : G → ℂ) (ν : H →ₗ[ℂ] ℂ) (hν : Function.Injective fun w : W => w.val ν)
    (hθ : HasRegularEigenfunctionGerms θ
      (highestWeightVermaCentralCharacter (R.isSplitCartan_cartanSliceSubalgebra h hh.1)
        hX (ν - C.rho X))) :
    ∃ c : W → ℂ, ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      P.splitWallDenominator B b (C.rho X) (z,t) * θ (rankOneRayPoint b P.coroot (z,t)) =
        ∑ᶠ w, c w * Complex.exp (cartanSliceWeylRate e ν w (P.splitWallChart (z,t))) := by
  obtain ⟨r, hr, hreg⟩ := P.exists_regular_splitWallTube hh hb hk h₀ B
  have hfix := R.mem_cartanSubgroup.mp b.property
  obtain ⟨a,c,ha,he⟩ := R.hasCartanSliceExpansion_of_regularEigenfunctionGerms h B hR hh.1 hX C
    (b : G) (fun y => hfix _ y.property) (P.isOpen_splitWallTube r)
    (P.isPreconnected_splitWallTube r) hreg θ ν hν hθ
  have ha' : a = R.cartanSliceAdjointEigenvalue B (b : G) := by
    funext j
    apply smul_left_injective ℂ (B.b.ne_zero j)
    exact (ha j).symm.trans
      (R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue hh.1 hfix B j)
  subst a
  refine ⟨c, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Z) hr] with z hz
  intro t ht
  exact he (show P.splitWallChart (z,t) ∈ P.splitWallTube r from ⟨(z,t), ⟨hz,ht⟩, rfl⟩)

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
