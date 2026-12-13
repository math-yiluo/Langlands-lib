import Langlands.Representation.RealReductive.CasimirCoefficientSeparation
import Langlands.Representation.RealReductive.CasimirMultiplierDistributionLimit

/-! # Finite-dimensional action of distributions supported on the maximal compact subgroup -/

noncomputable section

open Filter Function Langlands.LinearLieGroup Langlands.Archimedean Set MeasureTheory
open scoped ContDiff Manifold Topology Pointwise

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "D₀" => R.smoothTestFunctions
local notation "T" => Module.End ℂ D₀
local notation "K" => (R.maximalCompact : Set G)
local notation "τ" x => LinearEquiv.toLinearMap (R.leftTranslateSmoothTest x)

variable (V : HilbertRepresentation.{v,w} G) [FiniteDimensional ℂ V.Space]

private theorem smooth_finite_coefficient (x : V.Space) (F : V.Space →L[ℂ] ℂ) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => F (V.action g x)) := by
  obtain ⟨y, rfl⟩ := (R.finiteDimensionalHarishChandraEquiv V).surjective x
  exact contMDiff_orbitCoefficientFrechet (π := V.toFrechet) (R := R) y.2.2 F []

private theorem exists_cutoff_one :
    ∃ p : D₀, (p : G → ℂ) =ᶠ[𝓝ˢ K] fun _ => 1 := by
  obtain ⟨q, U, hU, hK, hq⟩ := exists_smoothTest_eqOn_nhds_isCompact (R := R)
    R.isCompact_maximalCompact (f := fun _ => 1) contMDiff_const
  exact ⟨q, mem_nhdsSet_iff_exists.mpr ⟨U, hU, hK, fun _ hg => hq hg⟩⟩

private def cutCoefficient (p : D₀) (x : V.Space) (F : Module.Dual ℂ V.Space) : D₀ := by
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff⟩
  exact ⟨fun g => (p : G → ℂ) g * F (V.action g x),
    p.2.1.mul (smooth_finite_coefficient (R := R) V x F.toContinuousLinearMap), p.2.2.mul_right⟩

private def dualAction (p : D₀) (a : T) : V.Space →ₗ[ℂ] Module.Dual ℂ (Module.Dual ℂ V.Space) where
  toFun x :=
    { toFun := fun F => (a (cutCoefficient V p x F) : G → ℂ) 1
      map_add' := by
        intro F H
        rw [show cutCoefficient V p x (F + H) = cutCoefficient V p x F + cutCoefficient V p x H by
              apply Subtype.ext; funext g; simp [cutCoefficient, mul_add], map_add]
        rfl
      map_smul' := by
        intro c F
        rw [show cutCoefficient V p x (c • F) = c • cutCoefficient V p x F by
              apply Subtype.ext; funext g; simp [cutCoefficient, mul_left_comm], map_smul]
        rfl }
  map_add' x y := by
    refine LinearMap.ext fun F => ?_
    change (a (cutCoefficient V p (x+y) F) : G → ℂ) 1 = _
    rw [show cutCoefficient V p (x+y) F = cutCoefficient V p x F + cutCoefficient V p y F by
        apply Subtype.ext; funext g; simp [cutCoefficient, mul_add], map_add]
    rfl
  map_smul' c x := by
    refine LinearMap.ext fun F => ?_
    change (a (cutCoefficient V p (c • x) F) : G → ℂ) 1 = _
    rw [show cutCoefficient V p (c • x) F = c • cutCoefficient V p x F by
        apply Subtype.ext; funext g; simp [cutCoefficient, mul_left_comm], map_smul]
    rfl

/-- Apply the operator at the identity to coefficients cut off near the maximal compact
subgroup and use the finite-dimensional bidual isomorphism. -/
def finiteDistributionAction (a : T) : V.Space →L[ℂ] V.Space :=
  ((Module.evalEquiv ℂ V.Space).symm.toLinearMap.comp
    (dualAction V (exists_cutoff_one (R := R)).choose a)).toContinuousLinearMap

variable [MeasurableSpace G] {μ : Measure G} {a : Module.End ℂ R.smoothTestFunctions} {b : Module.End ℂ R.smoothTestFunctions}

namespace IsIntegralExchange

theorem eq_one_of_eventuallyEq (ha : R.IsIntegralExchange μ a) {p q : D₀}
    (h : (p : G → ℂ) =ᶠ[𝓝ˢ K] (q : G → ℂ)) : (a p : G → ℂ) 1 = (a q : G → ℂ) 1 := by
  apply Classical.byContradiction
  intro hn
  have hn' : (a (p - q) : G → ℂ) 1 ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hn
  obtain ⟨g, hg, k, hk, hkg⟩ := ha.tsupport_subset (p-q) (subset_tsupport _ hn')
  have hgK : g ∈ K := (eq_inv_of_mul_eq_one_left hkg).symm ▸ R.maximalCompact.inv_mem hk
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hg
  exact (h.filter_mono (nhds_le_nhdsSet hgK)).mono fun _ he => sub_eq_zero.mpr he

theorem isDistributionActionValue (ha : R.IsIntegralExchange μ a) (x : V.Space) :
    R.IsDistributionActionValue V.action a x (finiteDistributionAction V a x) := by
  intro F f hf he
  let p := (exists_cutoff_one (R := R)).choose
  have hp := (exists_cutoff_one (R := R)).choose_spec
  rw [distributionPairing, dite_eq_left hf]
  refine (Module.apply_evalEquiv_symm_apply ℂ V.Space F.toLinearMap (dualAction V p a x)).trans ?_
  apply ha.eq_one_of_eventuallyEq (p := cutCoefficient V p x F.toLinearMap)
  exact (hp.and he).mono fun g h => (congrArg (· * F (V.action g x)) h.1).trans
    ((one_mul _).trans h.2.symm)

local notation "P" => finiteDistributionAction V

theorem apply_coefficient (ha : R.IsIntegralExchange μ a) (haL : ∀ g, Commute a (τ g))
    (x : V.Space) (F : V.Space →L[ℂ] ℂ) (q : D₀) {U : Set G} (ho : IsOpen U)
    (hq : EqOn (q : G → ℂ) (fun g => F (V.action g x)) U) (g : G) (hg : ∀ k ∈ K, g * k ∈ U) :
    (a q : G → ℂ) g = F (V.action g (P a x)) := by
  have h := ha.isDistributionActionValue V x (F.comp (V.action g))
    _ (R.leftTranslateSmoothTest g⁻¹ q).2 (mem_nhdsSet_iff_exists.mpr
      ⟨(g * ·) ⁻¹' U, ho.preimage (continuous_const.mul continuous_id), fun k hk => hg k hk, by
        intro k hk
        change (R.leftTranslateSmoothTest g⁻¹ q : G → ℂ) k = F (V.action g (V.action k x))
        rw [R.leftTranslateSmoothTest_apply, inv_inv, hq (show g * k ∈ U from hk)]
        dsimp only
        rw [map_mul]
        rfl⟩)
  rw [distributionPairing, dite_eq_left (R.leftTranslateSmoothTest g⁻¹ q).2] at h
  have he : a (R.leftTranslateSmoothTest g⁻¹ q) = R.leftTranslateSmoothTest g⁻¹ (a q) :=
    DFunLike.congr_fun (haL g⁻¹).eq q
  rw [he, R.leftTranslateSmoothTest_apply, inv_inv, mul_one] at h
  exact h.symm

variable [BorelSpace G] [IsFiniteMeasureOnCompacts μ]

theorem finiteDistributionAction_mul (ha : R.IsIntegralExchange μ a) (hb : R.IsIntegralExchange μ b)
    (hbL : ∀ g, Commute b (τ g)) (x : V.Space) : P (a * b) x = P a (P b x) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun F => ?_
  obtain ⟨q, U, ho, hK, hq⟩ := exists_smoothTest_eqOn_nhds_isCompact R.isCompact_maximalCompact
    (smooth_finite_coefficient (R := R) V x F)
  have he := (ha.mul hb).isDistributionActionValue V x F q q.2
    (mem_nhdsSet_iff_exists.mpr ⟨U, ho, hK, fun _ hg => hq hg⟩)
  obtain ⟨S, W, hS, -, hKS, hKW, hSW⟩ := generalized_tube_lemma R.isCompact_maximalCompact
    R.isCompact_maximalCompact (ho.preimage (continuous_fst.mul continuous_snd))
    (fun _ hg => hK (R.maximalCompact.mul_mem hg.1 hg.2))
  have he' := ha.isDistributionActionValue V (P b x) F (b q) (b q).2
    (mem_nhdsSet_iff_exists.mpr ⟨S, hS, hKS, fun g hg =>
      hb.apply_coefficient V hbL x F q ho hq g fun k hk => hSW (show (g,k) ∈ S ×ˢ W from ⟨hg,hKW hk⟩)⟩)
  rw [he, he', distributionPairing, distributionPairing, dite_eq_left q.2, dite_eq_left (b q).2]
  rfl

omit [BorelSpace G] [IsFiniteMeasureOnCompacts μ] in
private theorem integral_replace {ν : Measure G} (p : D₀) {f q : G → ℂ}
    (h : EqOn f q (tsupport (p : G → ℂ))) :
    (∫ g, (p : G → ℂ) g * f g ∂ν) = ∫ g, (p : G → ℂ) g * q g ∂ν := by
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  by_cases hg : (p : G → ℂ) g = 0
  · simp [hg]
  exact congrArg ((p : G → ℂ) g * ·) (h (subset_tsupport _ hg))

variable [μ.IsMulRightInvariant]

omit [IsFiniteMeasureOnCompacts μ] in
theorem integral_rightConvolution_coefficient (ha : R.IsIntegralExchange μ a)
    (haL : ∀ g, Commute a (τ g)) (p : D₀) (x : V.Space) (F : V.Space →L[ℂ] ℂ) :
    (∫ g, R.rightConvolution p a g * F (V.action g x) ∂μ) =
      ∫ g, (p : G → ℂ) g * F (V.action g (P a x)) ∂μ := by
  obtain ⟨q, U, ho, hS, hq⟩ := exists_smoothTest_eqOn_nhds_isCompact
    (p.2.2.isCompact.mul R.isCompact_maximalCompact) (smooth_finite_coefficient (R := R) V x F)
  refine (integral_replace (ν := μ) (ha.rightTestAction p)
    (hq.mono ((ha.tsupport_rightConvolution_subset p).trans hS)).symm).trans ?_
  rw [ha.integral_rightTestAction_mul haL]
  exact integral_replace p fun g hg => ha.apply_coefficient V haL x F q ho hq g
    (fun k hk => hS ⟨g, hg, k, hk, rfl⟩)

omit [MeasurableSpace G] [BorelSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulRightInvariant] in
theorem leftConvolution_eq_invert (haL : ∀ g, Commute a (τ g)) (p : D₀) :
    R.leftConvolution a p = (R.invertSmoothTest (a (R.invertSmoothTest p)) : G → ℂ) := by
  funext g
  have hslice : (fun y => (p : G → ℂ) (y⁻¹ * g)) =
      (R.leftTranslateSmoothTest g (R.invertSmoothTest p) : G → ℂ) := by
    funext y
    rw [R.leftTranslateSmoothTest_apply, R.invertSmoothTest_apply, mul_inv_rev, inv_inv]
  rw [leftConvolution, hslice, distributionPairing,
    dite_eq_left (R.leftTranslateSmoothTest g (R.invertSmoothTest p)).2]
  have he : a (R.leftTranslateSmoothTest g (R.invertSmoothTest p)) =
      R.leftTranslateSmoothTest g (a (R.invertSmoothTest p)) :=
    DFunLike.congr_fun (haL g).eq _
  rw [he, R.leftTranslateSmoothTest_apply, mul_one]
  rfl

variable [μ.IsInvInvariant]

omit [IsFiniteMeasureOnCompacts μ] in
theorem integral_leftConvolution_coefficient (ha : R.IsIntegralExchange μ a)
    (haL : ∀ g, Commute a (τ g)) (p : D₀) (x : V.Space) (F : V.Space →L[ℂ] ℂ) :
    (∫ g, R.leftConvolution a p g * F (V.action g x) ∂μ) =
      ∫ g, (p : G → ℂ) g * (F.comp (P a)) (V.action g x) ∂μ := by
  let r := R.invertSmoothTest (a (R.invertSmoothTest p))
  obtain ⟨q, U, ho, hS, hq⟩ := exists_smoothTest_eqOn_nhds_isCompact
    (r.2.2.isCompact.union (R.isCompact_maximalCompact.mul p.2.2.isCompact))
    (smooth_finite_coefficient (R := R) V x F)
  rw [leftConvolution_eq_invert haL]
  refine (integral_replace (ν := μ) r (hq.mono (subset_union_left.trans hS)).symm).trans ?_
  let t := R.invertSmoothTest (ha.rightTestAction (R.invertSmoothTest q))
  have he : (∫ g, (r : G → ℂ) g * (q : G → ℂ) g ∂μ) =
      ∫ g, (p : G → ℂ) g * (t : G → ℂ) g ∂μ := by
    have h := ha.integral_rightTestAction_mul haL (R.invertSmoothTest q) (R.invertSmoothTest p)
    rw [← integral_inv_eq_self (fun g => (r : G → ℂ) g * (q : G → ℂ) g) μ,
      ← integral_inv_eq_self (fun g => (p : G → ℂ) g * (t : G → ℂ) g) μ]
    simpa only [r, t, R.invertSmoothTest_apply, inv_inv, mul_comm] using h.symm
  refine he.trans (integral_replace p ?_)
  intro g hg
  change R.rightConvolution (R.invertSmoothTest q) a g⁻¹ = F (P a (V.action g x))
  simp only [rightConvolution, R.invertSmoothTest_apply, mul_inv_rev, inv_inv]
  have hm : (fun k => (q : G → ℂ) (k * g)) ∈ D₀ :=
    R.comp_mem_smoothTestFunctions q.2 (Homeomorph.mulRight g) (contMDiff_id.mul contMDiff_const)
  symm
  apply ha.isDistributionActionValue V (V.action g x) F _ hm
  refine mem_nhdsSet_iff_exists.mpr ⟨(· * g) ⁻¹' U, ho.preimage (continuous_id.mul continuous_const),
    fun k hk => hS (Or.inr ⟨k, hk, g, hg, rfl⟩), ?_⟩
  intro k hk
  change (q : G → ℂ) (k * g) = F (V.action k (V.action g x))
  exact (hq (show k * g ∈ U from hk)).trans (by dsimp only; rw [map_mul]; rfl)

end IsIntegralExchange
end Langlands.RealReductive.RealReductiveGroup
