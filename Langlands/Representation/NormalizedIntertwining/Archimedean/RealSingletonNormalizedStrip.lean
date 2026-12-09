import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedValues

/-! # The real singleton inversion strip -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.RealSingletonFourier

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
  BlockShape RealRankOneMoments

open private real_singleton_angleIntegral
  from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedSwap
open private normFactors
  from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedValues

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "PS" => realParameterSystem

set_option maxHeartbeats 3200000 in
/-- The singleton swap is regular when the real part of the effective
exponent difference is greater than negative one. -/
theorem normalizedHolomorphicAt_of_difference_re_gt_neg_one {n : ℕ} {i j : Fin n}
    {π : Blocks ℝ (singletons n)} (hij : j.val = i.val + 1) (a : ℝˣ)
    (d : Fin n → RealCharacterData)
    (hmem : ∀ l, RealRankOneStandardModule.characterVector (d l) ∈ (π l).space)
    (hχ : ∀ l (v : (π l).KFinite) g, v.val g = (realSingletonChar d l g : ℂ) * v.val 1)
    (s : Fin n → ℂ) (hs : -1 < (difference d i j s).re) :
    IsNormalizedHolomorphicAt (B := singletons n) PS a (Equiv.swap i j) π s := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let ds (l : Fin n) : List realParameterSystem.Param := [.character (d l)]
  let ε := ((d i).parity + (d j).parity).val
  let u := difference d i j
  have hds : IsBlockParameters PS π ds := fun l =>
    isRealLanglandsParameter_singleton_of_mem (π l) (d l) (hmem l)
  obtain ⟨U, hU, hUden⟩ := exists_real_adjacentPresentation_of_angleIntegral hij d hχ hmem
    (realParameterSystem.selfDualMeasure a) (parityRegularizer ε) (differentiable_parityRegularizer ε)
    (fun z hz => parityRegularizer_ne_zero (by positivity))
    (real_singleton_angleIntegral hij d hχ)
  let e (t : Fin n → ℂ) :=
    (realParameterSystem.pairEpsilon (ds i) ((ds j).map realParameterSystem.dual) a (t i - t j) : ℂ)
  let c (t : Fin n → ℂ) := (Real.pi : ℂ) ^ ((u t + (ε : ℂ)) / 2) * e t
  have hu : Differentiable ℂ u :=
    (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _
  have he : Differentiable ℂ e := (realPairEpsilon_differentiable a _ _).comp
    ((differentiable_apply i).sub (differentiable_apply j))
  have hb : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hshift : Differentiable ℂ (fun t => (u t + (ε : ℂ)) / 2) := by
    simpa only [div_eq_mul_inv] using (hu.add_const (ε : ℂ)).mul_const ((2 : ℂ)⁻¹)
  have hc : Differentiable ℂ c := by
    change Differentiable ℂ (fun t => (Real.pi : ℂ) ^ ((u t + (ε : ℂ)) / 2) * e t)
    exact (hshift.const_cpow (Or.inl hb)).mul he
  have hnum : normalizingNumerator PS σ ds s ≠ 0 := by
    rw [(normFactors hij a d s).1]
    apply inv_ne_zero
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    have hε : 0 ≤ (ε : ℝ) := Nat.cast_nonneg ε
    change -1 < (u s).re at hs
    linarith
  refine normalizedHolomorphicAt_of_den_factor hds hU hc (fun t => ?_) hnum
  rw [hUden, (normFactors hij a d t).2]
  change (Complex.Gammaℝ (u t + (ε : ℂ)))⁻¹ * e t = parityRegularizer ε (u t) * c t
  rw [Complex.Gammaℝ, mul_inv, ← Complex.cpow_neg, neg_div, neg_neg]
  unfold c parityRegularizer
  ring

/-- Adjacent normalized exchanges of real discrete-series singleton blocks
are holomorphic throughout the strict inversion half-plane. -/
def RealDiscreteSingletonStripStatement : Prop :=
  ∀ (a : ℝˣ) (n : ℕ) (π : Blocks ℝ (singletons n)),
    (∀ l, (π l).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock PS (π l) x) →
    ∀ (i j : Fin n), j.val = i.val + 1 → ∀ s : Fin n → ℂ, -1 < (s i - s j).re →
      IsNormalizedHolomorphicAt (B := singletons n) PS a (Equiv.swap i j) π s

set_option maxHeartbeats 2000000 in
theorem realDiscreteSingletonStrip : RealDiscreteSingletonStripStatement := by
  intro a n π hπ i j hij s hs
  choose d hmem hχ using fun l => exists_realCharacterData_of_block (π l) (hπ l).1
  have ht (l : Fin n) : IsTemperedBlock PS (π l) := by
    obtain ⟨_, x, hpar, hunit, _⟩ := (hπ l).2
    refine ⟨[x], hpar, fun y hy => ?_⟩
    obtain rfl := List.mem_singleton.mp hy
    exact hunit.1
  have hds (l : Fin n) : IsRealLanglandsParameter (π l) [.character (d l)] :=
    isRealLanglandsParameter_singleton_of_mem (π l) (d l) (hmem l)
  have hdz (l : Fin n) : (d l).exponent.re = 0 := by
    have h := realBlockParameters_tempered (fun l => (hπ l).1) ht hds
    exact h.2 l (.character (d l)) (List.mem_singleton_self _)
  apply normalizedHolomorphicAt_of_difference_re_gt_neg_one hij a d hmem hχ s
  simpa only [difference, Complex.add_re, Complex.sub_re, hdz, add_zero, sub_zero] using hs

end Langlands.NormalizedIntertwining.Archimedean.RealSingletonFourier
