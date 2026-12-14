import Langlands.Representation.RealReductive.InnerOrbitalExtension
import Langlands.Representation.RealReductive.LocalCartanOrbitalContinuityStatement
import Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionProof
import Langlands.Representation.RealReductive.InvariantIntegralWallChart
import Langlands.Representation.RealReductive.RhoCoverExponentialDerivatives
import Langlands.Representation.RealReductive.CartanWeylDiscriminant
import Langlands.Representation.RealReductive.CartanPositiveSystemExists
import Langlands.Representation.RealReductive.EllipticCartanStructure
import Langlands.Representation.RealReductive.CartanOrbitalWeightMajorants
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityReductionProof

/-! # Local convergence of Weyl integrands with all derivatives -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup Filter
open Langlands.Analysis
open scoped ContDiff _root_.Topology ENNReal NNReal ComplexConjugate

universe u v

namespace LocalOrbital

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Set V} {H W : ℕ → V → ℂ}

private theorem basis_bound (ho : IsOpen S) (hs : ∀ k, ContDiffOn ℝ ∞ (H k) S)
    (hl : ∀ w : List V, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ S, ‖lineDerivWord w (H k) x‖ ≤ ε) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ j ≤ N, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (H k) x‖ ≤ ε := by
  refine (eventually_all_finite (Set.finite_Iic N)).mpr fun j _ => ?_
  let b := Module.finBasis ℝ V
  let C := (∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖) ^ j
  have hm : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hv := eventually_all.mpr fun r : Fin j → Fin (Module.finrank ℝ V) =>
    hl (List.ofFn fun i => b (r i)) _ (div_pos he hm)
  filter_upwards [hv] with k hk
  intro x hx
  have hb (r : Fin j → Fin (Module.finrank ℝ V)) :
      ‖iteratedFDeriv ℝ j (H k) x (fun i => b (r i))‖ ≤ ε / max C 1 := by
    rw [← lineDerivWord_ofFn ho (hs k) j _ x hx]
    exact hk r x hx
  exact (norm_le_of_forall_basis_le b _ (div_pos he hm).le hb).trans
    ((mul_le_mul_of_nonneg_right (le_max_left C 1) (div_pos he hm).le).trans_eq
      (mul_div_cancel₀ _ hm.ne'))

private theorem signed_mul {δ : ℝ} (ho : IsOpen S) (hb : S ⊆ Metric.closedBall 0 δ)
    (hs : ∀ k, ContDiffOn ℝ ∞ (H k) S)
    (hl : ∀ w : List V, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ S, ‖lineDerivWord w (H k) x‖ ≤ ε)
    {a : V → ℂ} (ha : ContDiff ℝ ∞ a)
    (hw : ∀ k, ∀ x ∈ S, (W k =ᶠ[𝓝 x] fun y => a y * H k y) ∨
      (W k =ᶠ[𝓝 x] fun y => -(a y * H k y))) :
    (∀ k, ContDiffOn ℝ ∞ (W k) S) ∧ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ j ≤ N, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (W k) x‖ ≤ ε := by
  constructor
  · intro k x hx
    have h := ha.contDiffAt.mul ((hs k x hx).contDiffAt (ho.mem_nhds hx))
    rcases hw k x hx with h'|h'
    · exact (h.congr_of_eventuallyEq h').contDiffWithinAt
    · exact (h.neg.congr_of_eventuallyEq h').contDiffWithinAt
  intro N ε he
  refine (eventually_all_finite (Set.finite_Iic N)).mpr fun j _ => ?_
  let C (x : V) := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i a x‖
  have hC : Continuous C := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (ha.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : V) δ).exists_bound_of_continuousOn hC.continuousOn
  have hm : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [basis_bound ho hs hl j (div_pos he hm)] with k hk
  intro x hx
  have hp := norm_iteratedFDerivWithin_mul_le ha.contDiffOn (hs k) ho.uniqueDiffOn hx
    (n := j) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx] at hp
  have hn : ‖iteratedFDeriv ℝ j (W k) x‖ = ‖iteratedFDeriv ℝ j (a * H k) x‖ := by
    rcases hw k x hx with h'|h'
    · rw [(h'.iteratedFDeriv ℝ j).eq_of_nhds]; rfl
    · change W k =ᶠ[𝓝 x] -(a * H k) at h'
      rw [(h'.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_neg_apply, norm_neg]
  rw [hn]
  apply hp.trans
  calc
    _ ≤ C x * (ε / max M 1) := by
      unfold C
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (hk (j-i) (Nat.sub_le _ _) x hx) (by positivity)
    _ ≤ max M 1 * (ε / max M 1) := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((hM x (hb hx)).trans (le_max_left _ _))) (div_pos he hm).le
    _ = ε := mul_div_cancel₀ _ hm.ne'

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

variable (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (s : 𝔥 →ₗ[ℝ] R.cartanZeroLieAlgebra 𝔥)

local notation "liftE" => (fun X : 𝔥 => R.rhoCoverExp hR hh hP (s X))

private theorem smooth_factor : ContDiff ℝ ∞
    (fun X : 𝔥 => conj (R.weylDenominator 𝔥 P (liftE X))) := by
  apply Complex.conjCLE.contDiff.comp
  unfold weylDenominator
  apply ContDiff.mul
  · let l := (R.rhoFunctional 𝔥 P).comp ((R.cartanZeroToCartan 𝔥).comp s)
    exact l.toContinuousLinearMap.contDiff.cexp
  apply contDiff_prod
  intro α hα
  apply contDiff_const.sub
  let l := α.comp ((R.cartanZeroToCartan 𝔥).comp s)
  have h : ContDiff ℝ ∞ (fun X => Complex.exp (-(l X))) := l.toContinuousLinearMap.contDiff.neg.cexp
  refine Eq.mpr (congrArg (ContDiff ℝ ∞) (funext fun X => ?_)) h
  change (((R.cartanRootCharacter 𝔥 α (R.cartanZeroExpToSubgroup hR hh.1 (s X)))⁻¹ : ℂˣ) : ℂ) = _
  rw [Units.val_inv_eq_inv_val, R.cartanRootCharacter_cartanZeroExp hR hh (hP.isCartanRoot hα),
    Complex.exp_neg]
  rfl

private theorem sign_near {x : 𝔥} (hx : liftE x ∈ R.rhoCoverRegularSet 𝔥 P) :
    (∀ᶠ y in 𝓝 x, R.realRootSign 𝔥 P (liftE y).val.1 = 1) ∨
    (∀ᶠ y in 𝓝 x, R.realRootSign 𝔥 P (liftE y).val.1 = -1) := by
  classical
  let p (y : 𝔥) := (∏ α ∈ P.filter (R.IsRealCartanRoot 𝔥),
    (1 - (((R.cartanRootCharacter 𝔥 α (liftE y).val.1)⁻¹ : ℂˣ) : ℂ))).re
  have hp : Continuous p := by
    apply Complex.continuous_re.comp
    refine continuous_finsetProd _ fun α _ => continuous_const.sub ?_
    have he := (R.continuous_rhoCoverExp hR hh hP).comp s.toContinuousLinearMap.continuous
    exact Units.continuous_val.comp (((R.continuous_cartanRootCharacter 𝔥 α).comp
      (continuous_fst.comp (continuous_subtype_val.comp he))).inv)
  have hn := R.realRootSign_ne_zero_of_isRegular hR hh P (liftE x).val.1
    (isRegular_of_mem_rhoCoverRegularSet hR hh hP (fun _ => R.finrank_cartanRootSpace_eq_one hh) hx)
  change ((SignType.sign (p x) : SignType) : ℝ) ≠ 0 at hn
  rcases lt_trichotomy 0 (p x) with h|h|h
  · left
    filter_upwards [hp.continuousAt.eventually (lt_mem_nhds h)] with y hy
    change ((SignType.sign (p y) : SignType) : ℝ) = 1
    simp [sign_eq_one_iff.mpr (show 0 < p y from hy)]
  · simp [← h] at hn
  · right
    filter_upwards [hp.continuousAt.eventually (gt_mem_nhds h)] with y hy
    change ((SignType.sign (p y) : SignType) : ℝ) = -1
    simp [sign_eq_neg_one_iff.mpr (show p y < 0 from hy)]

private theorem small_regular (hs : ∀ X, R.cartanZeroToCartan 𝔥 (s X) = X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : 𝔥, ‖X‖ < δ → R.IsRegularElement 𝔥 X →
      liftE X ∈ R.rhoCoverRegularSet 𝔥 P := by
  have he : ∀ᶠ X : 𝔥 in 𝓝 0, ∀ α ∈ P, ‖α X‖ < 2 * Real.pi := by
    refine (eventually_all_finite P.finite_toSet).mpr fun α _ => ?_
    exact (α.toContinuousLinearMap.continuous.norm.tendsto 0).eventually
      (gt_mem_nhds (by simp; positivity))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨δ,hδ,fun X hX hr α hα => ?_⟩
  change (R.cartanRootCharacter 𝔥 α (R.cartanZeroExpToSubgroup hR hh.1 (s X)) : ℂ) ≠ 1
  rw [R.cartanRootCharacter_cartanZeroExp hR hh (hP.isCartanRoot hα), hs]
  exact fun h => hr α (hP.isCartanRoot hα) (eq_zero_of_exp_eq_one_of_norm_lt
    (hb X (by simpa using hX) α hα) h)

local notation "regSet" => R.rhoCoverRegularSet 𝔥 P
local notation "imSet" => R.rhoCoverImaginaryRegularSet 𝔥 P

private theorem chart_smooth {F : R.rhoCover 𝔥 P → ℂ}
    (hF : R.IsRhoCoverSmoothOn 𝔥 P imSet F) {U : Set 𝔥}
    (hu : ∀ X ∈ U, liftE X ∈ regSet) : ContDiffOn ℝ ∞ (fun X => F (liftE X)) U := by
  intro X hx
  have hy : (1 : R.rhoCover 𝔥 P) * R.rhoCoverExp hR hh hP (s X) ∈ imSet := by
    rw [one_mul]
    exact fun α hα _ => hu X hx α hα
  have h := contDiffAt_mul_rhoCoverExp hR hh hP hF 1 hy
  simp only [one_mul] at h
  exact (h.comp X s.toContinuousLinearMap.contDiff.contDiffAt).contDiffWithinAt

private theorem chart_word (F : R.rhoCover 𝔥 P → ℂ) (w : List 𝔥) (X : 𝔥) :
    lineDerivWord w (fun Y => F (liftE Y)) X =
      R.rhoCoverIteratedDerivative 𝔥 P (w.map s) F (liftE X) := by
  have h := rhoCoverIteratedDerivative_mul_rhoCoverExp hR hh hP F 1 (w.map s) (s X)
  simp only [one_mul] at h
  rw [h]
  simpa only [zero_add] using lineDerivWord_comp_affine s 0
    (fun Y => F (R.rhoCoverExp hR hh hP Y)) w X

open private orbitSub from Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityReductionProof

private theorem factor_eq (hs : ∀ X, R.cartanZeroToCartan 𝔥 (s X) = X)
    (h₀ : R.zeroGroup = ⊤) (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (f g : R.zeroGroup → ℂ) (X : 𝔥)
    (hf : Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥)
      ((liftE X).val.1 : R.zeroGroup) f) ν)
    (hg : Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥)
      ((liftE X).val.1 : R.zeroGroup) g) ν) :
    conj (R.weylDenominator 𝔥 P (liftE X)) * R.invariantIntegral 𝔥 P ν (f - g) (liftE X) =
      (R.realRootSign 𝔥 P (liftE X).val.1 : ℂ) *
      (R.weylOrbitalExp h₀ 𝔥 ν f X - R.weylOrbitalExp h₀ 𝔥 ν g X) := by
  have hex : ((liftE X).val.1 : R.zeroGroup) = R.fullExp h₀ X := by
    apply Subtype.ext
    change ((R.cartanZeroExp 𝔥 (s X) : R.zeroGroup) : G) = R.exp X
    rw [coe_cartanZeroExp, hs]
  have hd : conj (R.weylDenominator 𝔥 P (liftE X)) * R.weylDenominator 𝔥 P (liftE X) =
      (|R.weylDiscriminant (R.exp X)| : ℝ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, norm_weylDenominator_eq_sqrt_abs_discriminant hh hP,
      Real.sq_sqrt (abs_nonneg _), hex]
    rfl
  unfold invariantIntegral weylOrbitalExp cartanOrbitalIntegral
  simp only [orbitSub, Pi.sub_apply, integral_sub hf hg]
  rw [← hex, ← hd]
  ring

include hR in
set_option maxHeartbeats 600000 in
private theorem of_regularity (reg : InvariantIntegralRegularityStatement.{u,v}) :
    LocalCartanOrbitalContinuityStatement R := by
  intro _ h₀ _ 𝔥 hh μ _ μH _ _ ν hc
  obtain ⟨P,hP⟩ := exists_isCartanPositiveSystem hh
  have hsurj : Function.Surjective (R.cartanZeroToCartan 𝔥) := by
    intro X
    apply exists_cartanZeroToCartan_eq
    intro t
    rw [h₀]
    trivial
  obtain ⟨s,hs⟩ := (R.cartanZeroToCartan 𝔥).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  have hsec : ∀ X, R.cartanZeroToCartan 𝔥 (s X) = X := LinearMap.congr_fun hs
  obtain ⟨δ,hδ,hr⟩ := small_regular hR hh hP s hsec
  refine ⟨δ,hδ,?_⟩
  intro d f hf g hg ha
  let e (X : 𝔥) := R.rhoCoverExp hR hh hP (s X)
  let U := Metric.ball (0 : 𝔥) δ ∩ e ⁻¹' R.rhoCoverRegularSet 𝔥 P
  have ho : IsOpen U := Metric.isOpen_ball.inter (isOpen_rhoCoverRegularSet.preimage
    ((R.continuous_rhoCoverExp hR hh hP).comp s.toContinuousLinearMap.continuous))
  have hu : ∀ X ∈ U, e X ∈ R.rhoCoverRegularSet 𝔥 P := fun _ h => h.2
  have hsub : {X : 𝔥 | ‖X‖ < δ ∧ R.IsRegularElement 𝔥 X} ⊆ U :=
    fun X hx => ⟨by simpa using hx.1, hr X hx.1 hx.2⟩
  obtain ⟨hint,hext,hbd,_⟩ := reg A G R hR 𝔥 hh P hP d μ μH ν hc
  have hfg (k : ℕ) : R.schwartzSpace d (f - g k) := (schwartzSubmodule d).sub_mem hf (hg k)
  choose F hF heq using fun k => hext _ (hfg k)
  let H (k : ℕ) (X : 𝔥) := F k (e X)
  let D (k : ℕ) := R.weylOrbitalExp h₀ 𝔥 ν (g k) - R.weylOrbitalExp h₀ 𝔥 ν f
  have hl (w : List 𝔥) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ k in atTop, ∀ X ∈ U, ‖lineDerivWord w (H k) X‖ ≤ ε := by
    obtain ⟨K,n,l,r,t,hK⟩ := hbd (w.map s) 0 le_rfl
    let b (k : ℕ) (j : Fin n) := schwartzDerivativeSeminorm d (l j) (r j) (t j) (f - g k)
    have ht : Tendsto (fun k => ∑ j, b k j) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
        (fun j _ => ha (l j) (r j) (t j))
    have hm := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) ht (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hm
    filter_upwards [hm.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))] with k hk
    intro X hx
    apply (ENNReal.ofReal_le_ofReal_iff he.le).mp
    refine le_trans ?_ ((hK _ (hfg k) _ (hF k) (heq k)).trans (le_of_lt hk))
    apply le_iSup_of_le (e X)
    apply le_iSup_of_le (show e X ∈ R.rhoCoverImaginaryRegularSet 𝔥 P from
      fun α hα _ => hu X hx α hα)
    simp only [Real.rpow_zero, one_mul]
    exact le_of_eq (congrArg (fun z : ℂ => ENNReal.ofReal ‖z‖) (chart_word hR hh hP s (F k) w X))
  have hmul := signed_mul (W := D) ho (δ := δ) (fun _ hx => Metric.ball_subset_closedBall hx.1)
    (fun k => chart_smooth hR hh hP s (hF k) hu) hl (smooth_factor hR hh hP s)
  have hrel (k : ℕ) (X : 𝔥) (hx : X ∈ U) :
      conj (R.weylDenominator 𝔥 P (e X)) * H k X =
        (R.realRootSign 𝔥 P (e X).val.1 : ℂ) * (-(D k X)) := by
    unfold H D
    rw [heq k _ (hu X hx), Pi.sub_apply, neg_sub]
    exact factor_eq hR hh hP s hsec h₀ ν f (g k) X (hint _ hf _ (hu X hx))
      (hint _ (hg k) _ (hu X hx))
  obtain ⟨hsm,hlim⟩ := hmul (by
    intro k X hx
    rcases sign_near hR hh hP s (hu X hx) with hp|hn
    · right
      filter_upwards [ho.mem_nhds hx, hp] with Y hy hp'
      change D k Y = -(conj (R.weylDenominator 𝔥 P (e Y)) * H k Y)
      rw [hrel k Y hy, hp']; simp
    · left
      filter_upwards [ho.mem_nhds hx, hn] with Y hy hn'
      change D k Y = conj (R.weylDenominator 𝔥 P (e Y)) * H k Y
      rw [hrel k Y hy, hn']; simp)
  exact ⟨fun k => (hsm k).mono hsub, fun N ε he => (hlim N ε he).mono
    fun k hk j hj X hx hr' => hk j hj X (hsub ⟨hx,hr'⟩)⟩

open InnerOrbital
open private compactApproximationInSubmodule replay substConstants from
  Langlands.Representation.RealReductive.InnerOrbitalExtension

private theorem of_weight
    (hw : ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
      [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
      RegularOrbitalWeightIntegrableStatement R)
    (R : RealReductiveGroup A G) (hc : R.IsConnectedRealPoints) :
    LocalCartanOrbitalContinuityStatement R := by
  have compact := compactCartanTestReduction hw compactApproximationInSubmodule
    (compactCartanTestEstimateReduction compactCartanTestL1 compactCartanTestRadial)
    compactCartanTestExtension
  exact of_regularity hc (invariantIntegralRegularityReduction hw compact
    (parametricCompactCartanInvariantIntegralOfConstant compact) constantTermContinuity
    invariantIntegralLeviReduction)

open Lean Meta Elab Tactic

local elab "replay_local_regularity" : tactic => withMainContext do
  let (_, s) ← (replay ``of_weight).run {}
  let result := substConstants s (mkConst ``of_weight [.param `u, .param `v])
  closeMainGoalUsing `replay_local_regularity fun _ _ => pure result

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
private theorem of_dense :
    ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
      [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    (∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
      [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
      RegularOrbitalWeightIntegrableStatement R) →
    ∀ R : RealReductiveGroup A G, DenseInner R → LocalCartanOrbitalContinuityStatement R := by
  replay_local_regularity

end LocalOrbital

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Local continuity of the Weyl integrands in uniform derivative seminorms. -/
theorem localCartanOrbitalContinuity
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : LocalCartanOrbitalContinuityStatement R := by
  intro hI h₀ hc
  refine LocalOrbital.of_dense ?_ R (InnerOrbital.of_connected R hI) hI h₀ hc
  intro B _ _ _ _ _ H _ _ _ S
  exact regularOrbitalWeightIntegrableReduction S (regularOrbitalIntegralTemperedReduction S
    (regularOrbitalConstantTerm S) constantTermContinuity
    (fun P => ellipticOrbitalWeight P.leviGroup))

end Langlands.RealReductive
