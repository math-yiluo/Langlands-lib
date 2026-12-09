import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteAdjacentInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointRealDenominator
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientDivision
import Langlands.Representation.NormalizedIntertwining.Archimedean.ShiftInvariance

/-! # Cancellation of real adjacent poles by an injective opposite intertwiner -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  Langlands.Analysis.SeveralComplex BlockShape Set Filter
open scoped _root_.Topology

open private exists_entire_division_of_eventually_vanishes chartNumerator_transport from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientDivision
open private affineForm_ne_zero from Langlands.Analysis.SeveralComplex.EntireHyperplaneCancellation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "PS" => realParameterSystem

variable {n : ℕ} {B : BlockShape n} {π : Blocks ℝ B} {i j : Fin B.length}

private theorem num_injective_of_same_gap {a : ℝˣ} (hij : i.val + 1 = j.val)
    {Q : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j))}
    (hQ : IsNormalizedPresentation PS a (Equiv.swap i j) π Q)
    {s t : Fin B.length → ℂ} (ht : t i - t j = s i - s j)
    (hQt : Q.IsRegularAt t) (hInj : Function.Injective (Q.num s).val) :
    Function.Injective (Q.num t).val := by
  let u := t - s
  have hu : u i = u j := by
    change t i - s i = t j - s j
    linear_combination ht
  have htu : s + u = t := by simp [u]
  have hn (ds : Fin B.length → List RealBlock) :
      ∃ s, normalizingNumerator PS (Equiv.swap i j) ds s ≠ 0 :=
    exists_normalizingNumerator_ne_zero
      (fun xs ys z hz => realPairLFactorRightHalfPlaneRegularity xs ys z hz) _ _
  intro f g hfg
  have he (v : inducedKFinite π t) (w : Fin B.length → ℂ) (hw : w = s + u) :
      Q.den s • compactRestriction ((Q.num w).val (changeExponents B π t w v)) =
        Q.den w • compactRestriction ((Q.num s).val (changeExponents B π t s v)) := by
    subst w
    simpa only [changeExponents_trans_apply] using
      normalized_shift_cleared hij.symm hQ hn hu s (changeExponents B π t 0 v)
  have hef := he f t htu.symm
  have heg := he g t htu.symm
  simp only [changeExponents_self_apply] at hef heg
  have hc := (smul_right_injective _ hQt)
    (hef.symm.trans ((congrArg (fun w => Q.den s • compactRestriction w) hfg).trans heg))
  have h := hInj (compactRestriction_injective _ hc)
  simpa only [changeExponents_trans_apply, changeExponents_self_apply] using
    congrArg (changeExponents B π s t) h

section Opposite

local notation "σ" => (Equiv.swap i j)
local notation "B'" => (permutedShape B σ)
local notation "π'" => (permutedBlocks σ π)
local notation "θ" => (permutedParameter (B := B) σ)
local notation "τ" => (Equiv.swap (i : Fin (BlockShape.length (permutedShape B (Equiv.swap i j)))) j)

private theorem forward_num_eq_zero {a : ℝˣ} (hij : i.val + 1 = j.val)
    (hπ : ∀ l, (π l).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock PS (π l) x)
    {P : MeromorphicFamily π π' id θ}
    {Q : MeromorphicFamily π' (permutedBlocks (B := B') τ π') id (permutedParameter (B := B') τ)}
    (hP : IsNormalizedPresentation PS a σ π P)
    (hQ : IsNormalizedPresentation PS a (B := B') τ π' Q)
    {t : Fin B.length → ℂ} (hPt : P.den t = 0)
    (hQinj : Function.Injective (Q.num (θ t)).val) :
    (P.num t).val = 0 := by
  have hR : IsNormalizedHolomorphicAt PS a (σ * σ) π t := by
    rw [Equiv.swap_mul_self]
    choose x d hd _ _ using fun l => (hπ l).2
    exact normalizedHolomorphicAt_one PS a π t (ds := fun l => [d l]) hd
  obtain ⟨R, hR, hRt⟩ := hR
  have h := realDiscreteSeriesAdjacentInverse a n B π hπ i j hij P Q R hP hQ hR t
  rw [hPt, zero_mul, zero_smul] at h
  have hcomp := (smul_eq_zero.mp h).resolve_left hRt
  apply LinearMap.ext
  intro f
  exact hQinj ((LinearMap.congr_fun hcomp f).trans ((Q.num (θ t)).val.map_zero).symm)

set_option maxHeartbeats 1700000 in
/-- The forward normalized adjacent operator is regular if the opposite
normalized operator has a regular presentation with injective value. -/
theorem realDiscreteAdjacentHolomorphicAt_of_opposite_injective {a : ℝˣ} (hij : i.val + 1 = j.val)
    (hπ : ∀ l, (π l).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock PS (π l) x)
    {s : Fin B.length → ℂ}
    {Q : MeromorphicFamily π' (permutedBlocks (B := B') τ π') id (permutedParameter (B := B') τ)}
    (hQ : IsNormalizedPresentation PS a (B := B') τ π' Q)
    (hQs : Q.IsRegularAt (θ s)) (hQinj : Function.Injective (Q.value (θ s)).val) :
    IsNormalizedHolomorphicAt PS a σ π s := by
  obtain ⟨P, d, hP, hd, hden⟩ := discreteSeriesAdjacentRootPresentation_real a n B π hπ i j hij
  have hdne : d ≠ 0 := by
    intro he
    obtain ⟨t, ht⟩ := P.den_ne_zero
    exact ht (by rw [hden, he]; rfl)
  obtain ⟨k, v, hv, hvs, hfac⟩ := exists_entire_pow_factor hd hdne (s i - s j)
  let ℓ : (Fin B.length → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i : (Fin B.length → ℂ) →L[ℂ] ℂ) - ContinuousLinearMap.proj j
  have hℓ : ℓ ≠ 0 := by
    intro h
    have hi : j ≠ i := fun he => by obtain rfl := he; omega
    have he := DFunLike.congr_fun h (Pi.single i (1 : ℂ))
    simp [ℓ, Pi.single_eq_of_ne hi, Pi.single_eq_same] at he
  let b (t : Fin B.length → ℂ) := ℓ t - ℓ s
  have hb : Dense {t | b t ≠ 0} := dense_ne_zero (ℓ.differentiable.sub_const (ℓ s))
    (affineForm_ne_zero s hℓ)
  have hbd : Differentiable ℂ b := ℓ.differentiable.sub_const _
  have hθ : Differentiable ℂ θ := differentiable_pi.2 fun l => differentiable_apply (σ⁻¹ l)
  have hQnd : Differentiable ℂ (fun t => Q.den (θ t)) := Q.den_differentiable.comp hθ
  have hQloc : ∀ᶠ t in 𝓝 s, Q.den (θ t) ≠ 0 :=
    (isOpen_ne_fun hQnd.continuous continuous_const).eventually_mem hQs
  have hNum : Function.Injective (Q.num (θ s)).val := by
    intro f g h
    apply hQinj
    exact congrArg ((Q.den (θ s))⁻¹ • ·) h
  have hQlocInj : ∀ᶠ t in 𝓝 s, ℓ t = ℓ s → Function.Injective (Q.num (θ t)).val := by
    filter_upwards [hQloc] with t ht he
    apply num_injective_of_same_gap (B := B') (π := π') hij hQ _ ht hNum
    change t (σ⁻¹ i) - t (σ⁻¹ j) = s (σ⁻¹ i) - s (σ⁻¹ j)
    have hne : i ≠ j := fun he => by obtain rfl := he; omega
    rw [swap_inv_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]
    change t i - t j = s i - s j at he
    linear_combination -he
  let D (t : Fin B.length → ℂ) := v (ℓ t)
  have hD : Differentiable ℂ D := hv.comp ℓ.differentiable
  have hDs : D s ≠ 0 := hvs
  have hPfactor : ∀ t, P.den t = b t ^ k * D t := fun t => (hden t).trans (hfac (ℓ t))
  clear hden hfac
  induction k generalizing P with
  | zero =>
    refine ⟨P, hP, ?_⟩
    change P.den s ≠ 0
    rwa [hPfactor, pow_zero, one_mul]
  | succ k ih =>
    let d' (t : Fin B.length → ℂ) := b t ^ k * D t
    have hd' : Differentiable ℂ d' := (hbd.pow k).mul hD
    have hd'ne : ∃ t, d' t ≠ 0 := by
      obtain ⟨t, htD, htb⟩ :=
        hb.inter_open_nonempty _ (isOpen_ne_fun hD.continuous continuous_const) ⟨s, hDs⟩
      exact ⟨t, mul_ne_zero (pow_ne_zero _ htb) htD⟩
    have hdiv (f : inducedKFinite π 0) k m :=
      exists_entire_division_of_eventually_vanishes hℓ s
        (P.chartNumerator_differentiable (compactRestriction f) k m) (by
          filter_upwards [hQlocInj] with t ht he
          have hPt : P.den t = 0 := by simp [hPfactor t, b, he]
          have hzero := forward_num_eq_zero hij hπ hP hQ hPt (ht he)
          rw [← chartNumerator_transport, hzero, LinearMap.zero_apply, map_zero]
          rfl)
    obtain ⟨P', hP'den, hP'num⟩ := P.exists_dividedNumerator (fun l => (hπ (σ⁻¹ l)).1.2)
      continuous_id hθ.continuous
      b d' hb hd' hd'ne hdiv
    have hfac' (t) : P.den t = b t * d' t := by rw [hPfactor, pow_succ']; ring
    have hP' : IsNormalizedPresentation PS a σ π P' := by
      apply isNormalizedPresentation_of_cleared_eq (realPairEpsilon_differentiable a) hP
      intro t
      rw [hP'den, hfac', mul_comm, ← smul_smul, hP'num]
    exact ih P' hP' (congrFun hP'den)

end Opposite

end Langlands.NormalizedIntertwining.Archimedean
