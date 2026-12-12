import Langlands.Analysis.HolomorphicParameterPoleClearing
import Langlands.Representation.RealReductive.ChamberFaceMonodromy

/-! # Growth and pole clearing for the active face amplitudes -/

noncomputable section

set_option autoImplicit false

open Metric Set
open scoped Classical
open Langlands.Analysis

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I E : Type u} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Δ" => P.simpleRestrictedRoots
local notation "Axes" => I ⊕ Δ

/-- The subset of face parameters whose complementary real parts have a
fixed negative upper bound. -/
def chamberFaceInteriorParameterDomain (S : Set P.simpleRestrictedRoots) (a : Axes → ℝ) (δ : ℝ) :
    Set ((I ⊕ (Sᶜ : Set Δ)) → ℂ) :=
  {p | p ∈ P.chamberFaceParameterDomain S a δ ∧
    ∀ j : (Sᶜ : Set Δ), (p (Sum.inr j)).re < max (-P.chamberFaceDepth) (-(δ / 4))}

variable (S : Set P.simpleRestrictedRoots)
variable {a : I ⊕ P.simpleRestrictedRoots → ℝ} {δ : ℝ}

local notation "Params" => I ⊕ (Sᶜ : Set Δ)
local notation "U" => P.chamberFaceParameterDomain S a δ
local notation "r" => (fun _ : S => -P.chamberFaceDepth)
local notation "b" => max (-P.chamberFaceDepth) (-(δ / 4))
local notation "faceSplit" => P.chamberFaceLogarithmicSplit (I := I) S
local notation "B" => P.chamberFaceInteriorParameterDomain S a δ

omit [Fintype I] in
theorem isOpen_chamberFaceInteriorParameterDomain : IsOpen B := by
  have heq : B = U ∩ ⋂ j : (Sᶜ : Set Δ), {p | (p (Sum.inr j)).re < b} := by
    ext p
    simp only [chamberFaceInteriorParameterDomain, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [heq]
  exact (P.isOpen_chamberFaceParameterDomain S a δ).inter
    (isOpen_iInter_of_finite fun j : (Sᶜ : Set Δ) =>
      isOpen_lt (Complex.continuous_re.comp (continuous_apply (Sum.inr j))) continuous_const)

omit [Fintype I] in
theorem chamberFaceInteriorParameterDomain_nonempty (hδ : 0 < δ)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0) : (B).Nonempty := by
  let p : Params → ℂ := Sum.elim (fun i => (a (Sum.inl i) : ℂ))
    (fun j => ((a (Sum.inr j.val) - δ / 2 : ℝ) : ℂ))
  have hp (j : (Sᶜ : Set Δ)) : (p (Sum.inr j)).re < -(δ / 4) := by
    change ((a (Sum.inr j.val) - δ / 2 : ℝ) : ℂ).re < -(δ / 4)
    rw [Complex.ofReal_re]
    linarith [hn j.val j.property]
  refine ⟨p, fun j => ⟨(hp j).trans (by linarith), ?_⟩, fun j => ?_⟩
  · change dist (((a (Sum.inr j.val) - δ / 2 : ℝ) : ℂ)) (a (Sum.inr j.val) : ℂ) < δ
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq,
      show a (Sum.inr j.val) - δ / 2 - a (Sum.inr j.val) = -(δ / 2) by ring,
      abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  · exact (hp j).trans_le (le_max_right _ _)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
variable {A : (I ⊕ P.simpleRestrictedRoots) → (P.simpleRestrictedRoots → ℂ) → E →L[ℂ] E}

local notation "FaceSolutions" => P.chamberFaceContinuedSolutionSpace S a δ A

local instance faceAmplitudeSolutionAddCommGroup : AddCommGroup FaceSolutions :=
  Submodule.addCommGroup _

set_option maxHeartbeats 800000 in
/-- Evaluation on each deep active slice has a common exponential rate over
the interior parameter domain. The leading constant uses the value at one
fixed active logarithm on that slice. -/
theorem hasLogarithmicParameterGrowthRate_chamberFaceEvaluation
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (hδ : 0 < δ) (hA : ∀ i, ContinuousOn (A i) {z | ‖z‖ < 1})
    (φ : W →ₗ[ℂ] FaceSolutions) :
    HasLogarithmicParameterGrowthRate B r
      (fun q : (Params → ℂ) × (S → ℂ) =>
        holomorphicContinuationEvaluation φ ((faceSplit).symm q)) := by
  classical
  let C := P.complexLogarithmicChamber I
  let V := P.chamberFaceGermTube S a δ
  let L : (Axes → ℂ) →ₗ[ℝ] (Δ → ℂ) := LinearMap.pi fun j => LinearMap.proj (Sum.inr j)
  let D := L ⁻¹' logarithmicDomain (fun _ => b)
  have hD : Convex ℝ D := (convex_logarithmicDomain _).linear_preimage L
  have hb : b < 0 := max_lt (neg_lt_zero.mpr P.chamberFaceDepth_pos) (by linarith)
  have hDC : D ⊆ C := fun z hz => P.mem_complexLogarithmicChamber.mpr fun j =>
    (hz j).trans hb
  let K₀ := closedBall (0 : Δ → ℂ) (Real.exp b)
  have hK₀ : K₀ ⊆ {z : Δ → ℂ | ‖z‖ < 1} := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact hz.trans_lt (Real.exp_lt_one_iff.mpr hb)
  have hZ {z : Axes → ℂ} (hz : z ∈ D) : (fun j => Complex.exp (z (Sum.inr j))) ∈ K₀ := by
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos b).le).mpr fun j => ?_
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (hz j).le
  choose M hM using fun i => (isCompact_closedBall (0 : Δ → ℂ) (Real.exp b))
    |>.exists_bound_of_continuousOn ((hA i).mono hK₀)
  let m := ∑ i, max 0 (M i)
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hbound {z : Axes → ℂ} (hz : z ∈ D) (i : Axes) :
      ‖A i (fun j => Complex.exp (z (Sum.inr j)))‖ ≤ m :=
    ((hM i) _ (hZ hz)).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (M j)) (Finset.mem_univ _)))
  let φC : W →ₗ[ℂ] restrictedHolomorphicSystemSolutions
      (fun i z => A i (fun j => Complex.exp (z (Sum.inr j)))) C :=
    (LinearMap.fst ℂ _ _).comp ((FaceSolutions).subtype.comp φ)
  have heval {z : Axes → ℂ} (hzC : z ∈ C) (hzV : z ∈ V) :
      holomorphicContinuationEvaluation φ z = restrictedSystemEvaluation φC z := by
    ext v
    rw [holomorphicContinuationEvaluation_apply φ hzV, restrictedSystemEvaluation_apply φC hzC]
    exact ((φ v).property.2 z hzC hzV).symm
  let w₀ : S → ℂ := fun _ => ((-P.chamberFaceDepth - 1 : ℝ) : ℂ)
  have hw₀ : w₀ ∈ logarithmicDomain r := fun j => by
    simpa only [w₀, Complex.ofReal_re] using sub_lt_self (-P.chamberFaceDepth) zero_lt_one
  let k := (Fintype.card Axes : ℝ) * m
  have hk : 0 ≤ k := mul_nonneg (Nat.cast_nonneg _) hm
  let K := k * ‖(faceSplit).symm.toContinuousLinearMap‖
  have hK : 0 ≤ K := mul_nonneg hk (norm_nonneg _)
  refine ⟨K, fun p hp => ?_⟩
  let x := (faceSplit).symm (p, w₀)
  refine ⟨‖restrictedSystemEvaluation φC x‖ * Real.exp (K * (Real.pi + ‖w₀‖)),
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le, fun w hw him => ?_⟩
  let y := (faceSplit).symm (p, w)
  have hend (t : S → ℂ) (ht : t ∈ logarithmicDomain r) : (faceSplit).symm (p, t) ∈ D := by
    intro j
    by_cases hj : j ∈ S
    · change ((faceSplit).symm (p, t) (Sum.inr j)).re < b
      rw [P.chamberFaceLogarithmicSplit_symm_inr_active S (p, t) (⟨j, hj⟩ : S)]
      exact (ht ⟨j, hj⟩).trans_le (le_max_left _ _)
    · change ((faceSplit).symm (p, t) (Sum.inr j)).re < b
      rw [P.chamberFaceLogarithmicSplit_symm_inr_compl S (p, t) (⟨j, hj⟩ : (Sᶜ : Set Δ))]
      exact hp.2 ⟨j, hj⟩
  have hyV : y ∈ V := by
    rw [P.mem_chamberFaceGermTube_iff_logarithmicSplit S hδ, (faceSplit).apply_symm_apply]
    exact ⟨hp.1, hw⟩
  have hseg := hD.segment_subset (hend w₀ hw₀) (hend w hw)
  have hg := norm_restrictedSystemEvaluation_le φC (hDC (hend w₀ hw₀)) (hDC (hend w hw))
    (hseg.trans hDC) (fun z hz i => hbound (hseg hz) i)
  let s := ∑ i, |(w i).re|
  have hstrip : ‖w‖ ≤ s + Real.pi := by
    refine (pi_norm_le_iff_of_nonneg (by dsimp [s]; positivity)).mpr fun i => ?_
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (Finset.single_le_sum (fun j _ => abs_nonneg (w j).re) (Finset.mem_univ _))
        (him i))
  have hsub : ‖w - w₀‖ ≤ s + (Real.pi + ‖w₀‖) := by
    rw [← add_assoc]
    exact (norm_sub_le _ _).trans (add_le_add_left hstrip _)
  have hdist : ‖y - x‖ ≤ ‖(faceSplit).symm.toContinuousLinearMap‖ * ‖w - w₀‖ := by
    rw [show y - x = (faceSplit).symm ((p, w) - (p, w₀)) by rw [map_sub]]
    change ‖(faceSplit).symm.toContinuousLinearMap ((p, w) - (p, w₀))‖ ≤ _
    simpa only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      using (faceSplit).symm.toContinuousLinearMap.le_opNorm ((p, w) - (p, w₀))
  have hexp : k * ‖y - x‖ ≤ K * (s + (Real.pi + ‖w₀‖)) := by
    calc
      _ ≤ k * (‖(faceSplit).symm.toContinuousLinearMap‖ * ‖w - w₀‖) :=
        mul_le_mul_of_nonneg_left hdist hk
      _ = K * ‖w - w₀‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsub hK
  change ‖holomorphicContinuationEvaluation φ y‖ ≤ _
  rw [heval (hDC (hend w hw)) hyV]
  calc
    _ ≤ ‖restrictedSystemEvaluation φC x‖ * Real.exp (k * ‖y - x‖) := hg
    _ ≤ ‖restrictedSystemEvaluation φC x‖ * Real.exp (K * (s + (Real.pi + ‖w₀‖))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (norm_nonneg _)
    _ = _ := by
      rw [mul_add, add_comm (K * s), Real.exp_add, ← mul_assoc]

set_option maxHeartbeats 800000 in
/-- Each nonzero joint period block has a monomial multiple of its amplitude
holomorphic in the face parameters and in the active polydisc, including the
coordinate hyperplanes. -/
theorem exists_chamberFaceClearedMonodromyAmplitude [CompleteSpace E] [DecidableEq S]
    [FiniteDimensional ℂ FaceSolutions] (hδ : 0 < δ)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0)
    (hA : ∀ i, ContinuousOn (A i) {z | ‖z‖ < 1})
    {χ : S → ℂ} (hχ : periodJointBlock (P.chamberFaceBasicPeriod S (a := a) hδ A) χ ≠ ⊥)
    (f : periodJointBlock (P.chamberFaceBasicPeriod S (a := a) hδ A) χ)
    {s : S → ℝ} (hs : ∀ i, s i < r i) :
    ∃ (n : ℕ) (d : S → ℕ) (N : S → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
      (hcomm : ∀ i j, Commute (N i) (N j)) (v : Fin n → ℂ) (φ : (Fin n → ℂ) →ₗ[ℂ] FaceSolutions)
      (m : ℕ) (Q : (Params → ℂ) × (S → ℂ) → (Fin n → ℂ) →L[ℂ] E),
      φ v = f.val ∧ (∀ i, N i ^ d i = 0) ∧ DifferentiableOn ℂ Q (U ×ˢ logarithmicPolydisc s) ∧
      ∀ (p : Params → ℂ), p ∈ U → ∀ (w : S → ℂ), w ∈ logarithmicDomain s →
        Q (p, coordinateExp w) = (coordinateMonomial m (coordinateExp w) : ℂ) •
          logarithmicMonodromyAmplitude
            (fun t => holomorphicContinuationEvaluation φ ((faceSplit).symm (p, t))) χ N d hcomm w := by
  classical
  obtain ⟨n, d, N, hc, v, φ, Q, hφ, hN, hQ, hQeq⟩ :=
    P.exists_chamberFaceMonodromyAmplitude S hδ A hχ f
  let W := Fin n → ℂ
  let idW := ContinuousLinearMap.id ℂ W
  obtain ⟨D, l, hD, hpow⟩ := exists_norm_logarithmicMonodromyAmplitude_le
    (fun _ => idW) χ N d hc
  obtain ⟨K, hK⟩ := P.hasLogarithmicParameterGrowthRate_chamberFaceEvaluation S hδ hA φ
  have hBU : B ⊆ U := fun _ h => h.1
  have hg : HasLogarithmicParameterGrowthRate B r (fun q => Q (q.1, coordinateExp q.2)) := by
    refine ⟨K + l, fun p hp => ?_⟩
    obtain ⟨C, hC, hb⟩ := hK p hp
    let D' := ‖idW‖ * D
    have hD' : 0 ≤ D' := mul_nonneg (norm_nonneg _) hD
    refine ⟨C * D', mul_nonneg hC hD', fun w hw hi => ?_⟩
    let ev := holomorphicContinuationEvaluation φ ((faceSplit).symm (p, w))
    let z := ∑ i, |(w i).re|
    let power := monodromyTuplePower χ N d hc (-logarithmicPeriodParameter w)
    have hpw : ‖power‖ ≤ D' * Real.exp (l * z) := by
      simpa only [idW, power, logarithmicMonodromyAmplitude, ContinuousLinearMap.id_comp, D', z,
        mul_assoc] using hpow w hi
    change ‖Q (p, coordinateExp w)‖ ≤ C * D' * Real.exp ((K + l) * z)
    rw [hQeq p (hBU hp) w hw]
    calc
      ‖ev.comp power‖ ≤ ‖ev‖ * ‖power‖ := ev.opNorm_comp_le _
      _ ≤ (C * Real.exp (K * z)) * (D' * Real.exp (l * z)) :=
        mul_le_mul (hb w hw hi) hpw (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ = _ := by rw [add_mul, Real.exp_add]; ring
  obtain ⟨m, H, hH, heq⟩ := exists_holomorphic_parameter_monomialExtension
    (P.isOpen_chamberFaceParameterDomain S a δ) (P.convex_chamberFaceParameterDomain S a δ).isPreconnected
    (P.isOpen_chamberFaceInteriorParameterDomain S) hBU
    (P.chamberFaceInteriorParameterDomain_nonempty S hδ hn)
    (fun _ => neg_nonpos.mpr P.chamberFaceDepth_pos.le) hs hQ hg
  refine ⟨n, d, N, hc, v, φ, m, H, hφ, hN, hH, fun p hp w hw => ?_⟩
  have hw' : w ∈ logarithmicDomain r := fun i => (hw i).trans (hs i)
  have he := heq (show (p, coordinateExp w) ∈ U ×ˢ puncturedPolydisc s from
    ⟨hp, mapsTo_coordinateExp s hw⟩)
  exact he.trans (congrArg (fun q => coordinateMonomial m (coordinateExp w) • q) (hQeq p hp w hw'))

end Langlands.RealReductive.ParabolicPair
