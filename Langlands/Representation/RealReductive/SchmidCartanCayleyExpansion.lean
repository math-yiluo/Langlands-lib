import Langlands.Representation.RealReductive.SchmidCartanCompactRay
import Langlands.Representation.RealReductive.CartanWallRegularChart

/-! # The compact ray expansion in the original Weyl indices -/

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

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

open private sliceForm_ext from Langlands.Representation.RealReductive.CartanSliceDiscriminant

theorem expChartCentralCharacter_parameter (h : LieSubalgebra ℝ R.lieAlgebra)
    (ht : R.IsCartanSubalgebra h) {X : R.cartanSliceSubalgebra h}
    (hX : IsRealRegular (R.cartanSliceSubalgebra h) X) (C : WeightBasis (R.cartanSliceSubalgebra h))
    (ν : R.cartanSliceSubalgebra h →ₗ[ℂ] ℂ) :
    ⇑(R.expChartCentralCharacter (R.cartanSliceParameterCharacter ht ν)) =
      highestWeightVermaCentralCharacter (R.isSplitCartan_cartanSliceSubalgebra h ht) hX
        (ν - C.rho X) := by
  funext z
  let E := Langlands.Algebra.LieEnvelopingEquiv.center R.expChartEnvelopingEquiv
  let ht' := R.isSplitCartan_cartanSliceSubalgebra h ht
  exact (congrArg (highestWeightParameterCharacter ht' ν) (E.apply_symm_apply z)).trans
    (highestWeightParameterCharacter_eq_verma ht' hX C ν z)

private theorem transport_orbit_injective {U V S T : Type*} (e : U ≃ V) (f : U → S) (g : V → T)
    (hf : Function.Injective f) (he : ∀ i j, g (e i) = g (e j) → f i = f j) :
    Function.Injective g := by
  intro u v
  obtain ⟨i,rfl⟩ := e.surjective u
  obtain ⟨j,rfl⟩ := e.surjective v
  exact fun h => congrArg e (hf (he i j h))

namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "K" => R.cartanSliceSubalgebra k
local notation "W'" => rootReflectionGroup K
local notation "e'" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv k)
local notation "φ" => P.inverseCayleyWeyl (And.left hh)
variable (Λ : h →ₗ[ℝ] ℂ)
local notation "ν" => R.cartanSliceForm h Λ
local notation "μ" => R.cartanSliceForm k (P.inverseCayleyForm (And.left hh) Λ)

set_option maxHeartbeats 1500000 in
theorem inverseCayley_orbit_injective (hν : Function.Injective fun w : W => w.val ν) :
    Function.Injective fun v : W' => v.val μ := by
  refine transport_orbit_injective (φ).toEquiv (fun w : W => w.val ν)
    (fun v : W' => v.val μ) hν ?_
  intro j l he
  apply sliceForm_ext R
  intro x
  exact (P.inverseCayleyWeyl_apply hh.1 Λ j (R.complexCartanOne x)).symm.trans
    ((LinearMap.congr_fun he _).trans (P.inverseCayleyWeyl_apply hh.1 Λ l (R.complexCartanOne x)))

private theorem compact_rate_calc {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f : U →ₗ[ℝ] ℂ) (x y : U) (t r : ℝ) (v u : ℂ) (hx : f x = v)
    (hy : f y = Complex.I * u) (hu : (r : ℂ) = u) :
    f (x + t • y) = v + Complex.I * (r * t : ℝ) := by
  rw [map_add, map_smul, hx, hy, Complex.real_smul, Complex.ofReal_mul, hu]
  ring

include hα in
set_option maxHeartbeats 1800000 in
theorem inverseCayley_compactWallChart_rate (hr : ∀ i : ReflectionRoot H, (ν i.coroot).im = 0)
    (w : W) (p : Z × ℝ) :
    cartanSliceWeylRate e' μ (φ w) (P.compactWallChart hh p) =
      wallOrbitWeight α ν w p.1 + Complex.I * (P.wallNormalRate ν w * p.2 : ℝ) := by
  change R.cartanSliceRestrictForm k (((φ w)⁻¹).val μ)
      (P.inverseCayleyTangent hh.1 p.1 + p.2 • P.inverseCayleyNormal hh.1) = _
  rw [← map_inv]
  exact compact_rate_calc _ _ _ _ _ _ _ (P.inverseCayleyWeyl_tangent hh.1 Λ w⁻¹ p.1)
    (P.inverseCayleyWeyl_normal hh.1 Λ w⁻¹) (P.wallNormalRate_coe hh hα ν hr w)

/-- The compact half-ball in common wall coordinates. -/
def compactWallHalfBall (α : h →ₗ[ℝ] ℂ) (r : ℝ) : Set (rankOneRootKernel α × ℝ) :=
  Metric.ball 0 r ∩ {p | 0 < p.2}

theorem isOpen_compactWallHalfBall (r : ℝ) : IsOpen (compactWallHalfBall α r) :=
  Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_snd)

theorem isPreconnected_compactWallHalfBall (r : ℝ) : IsPreconnected (compactWallHalfBall α r) :=
  ((convex_ball (0 : Z × ℝ) r).inter
    (convex_halfSpace_gt (LinearMap.snd ℝ Z ℝ).isLinear 0)).isPreconnected

include hα hb in
theorem exists_regular_compactWallHalfBall (h₀ : R.zeroGroup = ⊤) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ P.compactWallChart hh '' compactWallHalfBall α r,
      R.IsRegular ((b : G) * R.cartanSlice k x) := by
  have hw := P.isCartanWallChart_compact hh hα hb (b' := P.compactWallPoint hh hα hb) rfl
  have he := hw.regular h₀ (P.isThetaStableCartan_inverseCayleyCartan hh)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact hball p hp.1 (ne_of_gt hp.2)

variable [T2Space G] [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]

include hα hb in
set_option maxHeartbeats 3200000 in
/-- The same central character admits a compact ray expansion in the original
Weyl indices, with imaginary normal exponents and the original wall weights. -/
theorem exists_compactRayNumerator (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤)
    {Y : K} (B : SortedWeightBasis K Y) (hY : IsRealRegular K Y) (C : WeightBasis K)
    (θ : G → ℂ) (hν : Function.Injective fun w : W => w.val ν)
    (hr : ∀ i : ReflectionRoot H, (ν i.coroot).im = 0)
    (hg : HasRegularEigenfunctionGerms θ
      (R.expChartCentralCharacter (R.cartanSliceParameterCharacter hh.1 ν))) :
    ∃ c : W → ℂ, HasRayCharacterFormula b P.compactDirection θ
      (P.compactWallDenominator hh B b (C.rho Y)) (P.compactRayNumerator ν Finset.univ c) := by
  obtain ⟨r, hr', hreg⟩ := P.exists_regular_compactWallHalfBall hh hα hb h₀
  let U := compactWallHalfBall α r
  let f := (P.compactWallChart hh).toContinuousLinearEquiv
  have hopen : IsOpen (f '' U) := f.isOpenMap _ (isOpen_compactWallHalfBall r)
  have hconn : IsPreconnected (f '' U) :=
    (isPreconnected_compactWallHalfBall r).image _ f.continuous.continuousOn
  have hfix := R.mem_cartanSubgroup.mp (P.compactWallPoint hh hα hb).property
  have hg' : HasRegularEigenfunctionGerms θ
      (highestWeightVermaCentralCharacter (R.isSplitCartan_cartanSliceSubalgebra k
        (P.isCartanSubalgebra_inverseCayleyCartan hh.1)) hY (μ - C.rho Y)) := by
    rw [← expChartCentralCharacter_parameter k (P.isCartanSubalgebra_inverseCayleyCartan hh.1) hY C,
      P.inverseCayleyForm_character hh.1 Λ]
    exact hg
  obtain ⟨a,c,ha,he⟩ := R.hasCartanSliceExpansion_of_regularEigenfunctionGerms k B
    (connectedRealPointsInnerType 𝔸 G R hR) (P.isCartanSubalgebra_inverseCayleyCartan hh.1) hY C
    (b : G) (fun y => hfix _ y.property) hopen hconn hreg θ μ
    (P.inverseCayley_orbit_injective hh Λ hν) hg'
  have ha' : a = R.cartanSliceAdjointEigenvalue B (b : G) := by
    funext j
    apply smul_left_injective ℂ (B.b.ne_zero j)
    exact (ha j).symm.trans
      (R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue
        (P.isCartanSubalgebra_inverseCayleyCartan hh.1) hfix B j)
  subst a
  let : Fintype W' := Fintype.ofEquiv _ (φ).toEquiv
  refine ⟨fun w => c (φ w), ?_⟩
  unfold HasRayCharacterFormula
  filter_upwards [Metric.ball_mem_nhds (0 : Z × ℝ) hr'] with p hp
  intro ht
  refine (he (show f p ∈ f '' U from ⟨p, ⟨hp, ht⟩, rfl⟩)).trans ?_
  change ∑ᶠ w : W', c w * Complex.exp (cartanSliceWeylRate e' μ w (P.compactWallChart hh p)) = _
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp (φ).toEquiv]
  exact Finset.sum_congr rfl fun w _ => congrArg (fun x => c (φ w) * Complex.exp x)
    (P.inverseCayley_compactWallChart_rate hh hα Λ hr w p)

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
