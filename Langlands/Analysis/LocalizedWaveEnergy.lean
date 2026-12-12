import Langlands.Analysis.SumOfSquaresWave
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The energy identity for a moving weight -/

noncomputable section

open Set
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis.SumOfSquares

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem re_inner_weight_comm {M : H →L[ℂ] H} (hM : M.IsSymmetric) (x y : H) :
    RCLike.re ⟪M x, y⟫_ℂ = RCLike.re ⟪M y, x⟫_ℂ := by
  have h := hM x y
  change ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ at h
  rw [h, inner_re_symm]

private theorem hasDerivAt_reApplyInnerSelf {M : ℝ → H →L[ℂ] H} {M' : H →L[ℂ] H}
    {z : ℝ → H} {z' : H} {t : ℝ} (hM : HasDerivAt M M' t) (hMs : (M t).IsSymmetric)
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => (M s).reApplyInnerSelf (z s))
      (M'.reApplyInnerSelf (z t) + 2 * RCLike.re ⟪M t (z t), z'⟫_ℂ) t := by
  have hMr := (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hM
  have hMz : HasDerivAt (fun s => M s (z s)) (M' (z t) + M t z') t := hMr.clm_apply hz
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hMz.inner ℂ hz)
  change HasDerivAt (fun s => (M s).reApplyInnerSelf (z s))
    (RCLike.re (⟪M t (z t), z'⟫_ℂ + ⟪M' (z t) + M t z', z t⟫_ℂ)) t at h
  convert h using 1
  rw [inner_add_left, map_add, map_add, re_inner_weight_comm hMs z' (z t)]
  change RCLike.re ⟪M' (z t), z t⟫_ℂ + 2 * RCLike.re ⟪M t (z t), z'⟫_ℂ = _
  ring

variable {ι : Type*} [Fintype ι] {D : Submodule ℂ H} (X : ι → D →ₗ[ℂ] D)

local notation "J" => inclusion X
local notation "Dᵢ" => weakDerivative X

/-- The weighted sum of the squares of the velocity, weak derivatives and displacement. -/
def localizedEnergy (M : H →L[ℂ] H) (u v : energySpace X) : ℝ :=
  M.reApplyInnerSelf (J v) + (∑ i, M.reApplyInnerSelf (Dᵢ i u)) + M.reApplyInnerSelf (J u)

theorem localizedEnergy_nonneg {M : H →L[ℂ] H} (hM : M.IsPositive) (u v : energySpace X) :
    0 ≤ localizedEnergy X M u v :=
  add_nonneg (add_nonneg (hM.2 _) (Finset.sum_nonneg fun _ _ => hM.2 _)) (hM.2 _)

theorem localizedEnergy_neg (M : H →L[ℂ] H) (u v : energySpace X) :
    localizedEnergy X (-M) u v = -localizedEnergy X M u v := by
  simp only [localizedEnergy, ContinuousLinearMap.reApplyInnerSelf, neg_apply,
    inner_neg_left, map_neg, Finset.sum_neg_distrib]
  ring

variable [CompleteSpace H]

set_option maxHeartbeats 600000 in
/-- The differentiated energy identity. The graph element `w` is the weighted velocity, with the
additional terms `C i` coming from the derivative of the weight. -/
theorem hasDerivAt_localizedEnergy (b t : ℝ) (x : H) {M : ℝ → H →L[ℂ] H}
    {M' : H →L[ℂ] H} (hM : HasDerivAt M M' t) (hMs : (M t).IsSymmetric)
    (C : ι → H →L[ℂ] H) (w : energySpace X)
    (hw : J w = M t (J (waveVelocityLift X b t x)))
    (hwD : ∀ i, Dᵢ i w =
      M t (Dᵢ i (waveVelocityLift X b t x)) + C i (J (waveVelocityLift X b t x))) :
    HasDerivAt (fun s => localizedEnergy X (M s) (waveLift X b s x) (waveVelocityLift X b s x))
      (localizedEnergy X M' (waveLift X b t x) (waveVelocityLift X b t x) +
        2 * b * RCLike.re ⟪M t (J (waveVelocityLift X b t x)), J (waveLift X b t x)⟫_ℂ -
        2 * ∑ i, RCLike.re ⟪C i (J (waveVelocityLift X b t x)), Dᵢ i (waveLift X b t x)⟫_ℂ) t := by
  let u := waveLift X b t x
  let v := waveVelocityLift X b t x
  let a := waveAccelerationLift X b t x
  have hu := hasDerivAt_waveLift X b t x
  have hv := hasDerivAt_waveVelocityLift X b t x
  have hkin := hasDerivAt_reApplyInnerSelf hM hMs
    ((ContinuousLinearMap.restrictScalars ℝ J).hasFDerivAt.comp_hasDerivAt t hv)
  have hgrad i := hasDerivAt_reApplyInnerSelf hM hMs
    ((ContinuousLinearMap.restrictScalars ℝ (Dᵢ i)).hasFDerivAt.comp_hasDerivAt t hu)
  have hmass := hasDerivAt_reApplyInnerSelf hM hMs
    ((ContinuousLinearMap.restrictScalars ℝ J).hasFDerivAt.comp_hasDerivAt t hu)
  have hder := (hkin.fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hgrad i)).fun_add hmass
  change HasDerivAt _ (M'.reApplyInnerSelf (J v) + 2 * RCLike.re ⟪M t (J v), J a⟫_ℂ +
    (∑ i, (M'.reApplyInnerSelf (Dᵢ i u) + 2 * RCLike.re ⟪M t (Dᵢ i u), Dᵢ i v⟫_ℂ)) +
    (M'.reApplyInnerSelf (J u) + 2 * RCLike.re ⟪M t (J u), J v⟫_ℂ)) t at hder
  have hacc : RCLike.re ⟪M t (J v), J a⟫_ℂ =
      (b - 1) * RCLike.re ⟪M t (J v), J u⟫_ℂ -
        (∑ i, RCLike.re ⟪M t (Dᵢ i v), Dᵢ i u⟫_ℂ) -
        ∑ i, RCLike.re ⟪C i (J v), Dᵢ i u⟫_ℂ := by
    have heq := inner_inclusion_waveAccelerationLift X b t x w
    rw [hw] at heq
    simp_rw [hwD, inner_add_left, Finset.sum_add_distrib, sub_add_eq_sub_sub] at heq
    have hre := congrArg (RCLike.reCLM (K := ℂ)) heq
    simp only [map_sub, map_sum, map_smul, smul_eq_mul] at hre
    exact hre
  have hgradSymm :
      (∑ i, RCLike.re ⟪M t (Dᵢ i u), Dᵢ i v⟫_ℂ) = ∑ i, RCLike.re ⟪M t (Dᵢ i v), Dᵢ i u⟫_ℂ :=
    Finset.sum_congr rfl fun i _ => re_inner_weight_comm hMs _ _
  change HasDerivAt _ (localizedEnergy X M' u v + 2 * b * RCLike.re ⟪M t (J v), J u⟫_ℂ -
    2 * ∑ i, RCLike.re ⟪C i (J v), Dᵢ i u⟫_ℂ) t
  convert hder using 1
  · rfl
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hgradSymm, hacc,
      re_inner_weight_comm hMs (J u) (J v)]
    unfold localizedEnergy
    ring

omit [CompleteSpace H] in
private theorem abs_weighted_cross_le {M : H →L[ℂ] H} (hM : M.IsPositive) (x y : H) :
    |2 * RCLike.re ⟪M x, y⟫_ℂ| ≤ M.reApplyInnerSelf x + M.reApplyInnerSelf y := by
  have hp := hM.2 (x + y)
  have hm := hM.2 (x - y)
  simp only [ContinuousLinearMap.reApplyInnerSelf, map_add, inner_add_left, inner_add_right,
    re_inner_weight_comm hM.1 y x] at hp
  simp only [ContinuousLinearMap.reApplyInnerSelf, map_sub, inner_sub_left, inner_sub_right,
    re_inner_weight_comm hM.1 y x] at hm
  change |2 * RCLike.re ⟪M x, y⟫_ℂ| ≤ RCLike.re ⟪M x, x⟫_ℂ + RCLike.re ⟪M y, y⟫_ℂ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Localized energy remains zero when the flux is absorbed by the decrease of the weight. -/
theorem localizedEnergy_eq_zero (b : ℝ) (x : H) (M N : ℝ → H →L[ℂ] H)
    (C : ℝ → ι → H →L[ℂ] H) (hM : ∀ t ≥ 0, HasDerivAt M (-N t) t)
    (hMp : ∀ t ≥ 0, (M t).IsPositive)
    (hw : ∀ t ≥ 0, ∃ w : energySpace X, J w = M t (J (waveVelocityLift X b t x)) ∧
      ∀ i, Dᵢ i w = M t (Dᵢ i (waveVelocityLift X b t x)) + C t i (J (waveVelocityLift X b t x)))
    (hflux : ∀ t ≥ 0,
      |2 * ∑ i, RCLike.re ⟪C t i (J (waveVelocityLift X b t x)), Dᵢ i (waveLift X b t x)⟫_ℂ| ≤
        localizedEnergy X (N t) (waveLift X b t x) (waveVelocityLift X b t x))
    (hinit : localizedEnergy X (M 0) (waveLift X b 0 x) (waveVelocityLift X b 0 x) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    localizedEnergy X (M t) (waveLift X b t x) (waveVelocityLift X b t x) = 0 := by
  let e (s : ℝ) := localizedEnergy X (M s) (waveLift X b s x) (waveVelocityLift X b s x)
  have hd (s : ℝ) (hs : 0 ≤ s) : ∃ e', HasDerivAt e e' s ∧ e' ≤ |b| * e s := by
    obtain ⟨w, hw₀, hwD⟩ := hw s hs
    let u := waveLift X b s x
    let v := waveVelocityLift X b s x
    have he := hasDerivAt_localizedEnergy X b s x (hM s hs) (hMp s hs).1 (C s) w hw₀ hwD
    have hpot : 2 * b * RCLike.re ⟪M s (J v), J u⟫_ℂ ≤ |b| * e s := by
      calc
        _ = b * (2 * RCLike.re ⟪M s (J v), J u⟫_ℂ) := by ring
        _ ≤ |b * (2 * RCLike.re ⟪M s (J v), J u⟫_ℂ)| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg b)
          refine (abs_weighted_cross_le (hMp s hs) _ _).trans ?_
          unfold e localizedEnergy
          have hgrad : 0 ≤ ∑ i, (M s).reApplyInnerSelf (Dᵢ i u) :=
            Finset.sum_nonneg fun _ _ => (hMp s hs).2 _
          change (M s).reApplyInnerSelf (J v) + (M s).reApplyInnerSelf (J u) ≤
            (M s).reApplyInnerSelf (J v) + (∑ i, (M s).reApplyInnerSelf (Dᵢ i u)) +
              (M s).reApplyInnerSelf (J u)
          linarith
    have hf := (neg_abs_le (2 * ∑ i, RCLike.re ⟪C s i (J v), Dᵢ i u⟫_ℂ)).trans'
      (neg_le_neg (hflux s hs))
    refine ⟨_, he, ?_⟩
    rw [localizedEnergy_neg]
    change -localizedEnergy X (N s) u v + 2 * b * RCLike.re ⟪M s (J v), J u⟫_ℂ -
      2 * ∑ i, RCLike.re ⟪C s i (J v), Dᵢ i u⟫_ℂ ≤ |b| * e s
    linarith
  let f (s : ℝ) := Real.exp (-|b| * s) * e s
  have hdf (s : ℝ) (hs : 0 ≤ s) : ∃ f', HasDerivAt f f' s ∧ f' ≤ 0 := by
    obtain ⟨e', he', hle⟩ := hd s hs
    have hexp := (Real.hasDerivAt_exp (-|b| * s)).comp s ((hasDerivAt_id s).const_mul (-|b|))
    refine ⟨Real.exp (-|b| * s) * (e' - |b| * e s), ?_,
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr hle)⟩
    convert hexp.mul he' using 1
    · rfl
    · simp only [Function.comp_apply, mul_one]
      ring
  have hanti : AntitoneOn f (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun s hs => (hdf s hs).choose_spec.1.continuousAt.continuousWithinAt)
    (fun s hs => (hdf s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => by
      obtain ⟨f', h, hle⟩ := hdf s (interior_subset hs)
      rwa [h.deriv])
  have hbound := hanti (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
  have hzero : f 0 = 0 := by
    change Real.exp (-|b| * 0) * e 0 = 0
    rw [show e 0 = 0 from hinit, mul_zero]
  rw [hzero] at hbound
  exact le_antisymm (nonpos_of_mul_nonpos_right hbound (Real.exp_pos _))
    (localizedEnergy_nonneg X (hMp t ht) _ _)

end Langlands.Analysis.SumOfSquares
