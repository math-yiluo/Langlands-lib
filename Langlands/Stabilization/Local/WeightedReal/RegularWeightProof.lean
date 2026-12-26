import Langlands.Stabilization.Local.WeightedReal.RegularWeight
import Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeightProof

/-! # The regular block weight from paired intertwining maps -/

noncomputable section

open Filter Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

namespace RegularWeight
open BanachWeight

private theorem smooth_comp {X H K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    {f : X → K →L[ℂ] H} {g : X → H →L[ℂ] K} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (f y).comp (g y)) x :=
  ((ContinuousLinearMap.compL ℂ H K H).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff
    |>.comp₂_contDiffAt hf hg

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, NormedSpace ℂ (K S)]
  {J : ∀ S, StrongDual ℝ a → H →L[ℂ] K S} {J' : ∀ S, StrongDual ℝ a → K S →L[ℂ] H}
  (h : RegularData R a J J')

omit [FiniteDimensional ℝ E] in
private theorem half_tendsto (a : Submodule ℝ E) :
    Tendsto (fun Λ : StrongDual ℝ a => (2 : ℝ)⁻¹ • Λ) (𝓝 0) (𝓝 0) := by
  simpa only [smul_zero, id_eq] using
    (tendsto_id (α := StrongDual ℝ a) (x := 𝓝 0)).const_smul (2 : ℝ)⁻¹

include h in
private theorem chamber_smooth :
    ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a,
      ContDiffAt ℝ ∞ (chamber a J J' S) Λ := by
  have := FiniteDimensional.complete ℂ H
  rw [eventually_all_finset]
  intro S hS
  have hD : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ContDiffAt ℝ ∞ (product a J J' S) Λ := by
    filter_upwards [h.smooth] with Λ hΛ
    exact smooth_comp (hΛ S hS).2 (hΛ S hS).1
  have hunit : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), IsUnit (product a J J' S Λ) :=
    hD.self_of_nhds.continuousAt.eventually (Units.isOpen.eventually_mem (h.base S hS).2)
  filter_upwards [h.smooth, (half_tendsto a).eventually (hD.and hunit)] with Λ hj hΛ
  obtain ⟨hhalf, u, hu⟩ := hΛ
  have hi : ContDiffAt ℝ ∞ Ring.inverse (product a J J' S ((2 : ℝ)⁻¹ • Λ)) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hd : ContDiffAt ℝ ∞ (fun t => product a J J' S ((2 : ℝ)⁻¹ • t)) Λ :=
    hhalf.comp Λ ((contDiff_const_smul (2 : ℝ)⁻¹).contDiffAt)
  exact (contDiffAt_const.mul (hi.comp Λ hd)).mul (smooth_comp contDiffAt_const (hj S hS).1)

omit [FiniteDimensional ℂ H] in
include h in
private theorem chamber_zero (S : Finset E) (hS : S ∈ parabolics R a) :
    chamber a J J' S 0 = 1 := by
  rw [chamber, smul_zero, Ring.mul_inverse_cancel _ (h.base S hS).2,
    one_mul, (h.base S hS).1.inverse_comp_self]
  rfl

include h in
private theorem germ : SmoothGerm R a (chamber a J J') := by
  obtain ⟨D, hD, hw⟩ := h.walls
  filter_upwards [chamber_smooth h, hD, (half_tendsto a) hD] with Λ hs hΛ hh
  refine ⟨hs, ?_⟩
  intro S hS T hT v had hv
  obtain ⟨A, C, hc⟩ := hw S hS T hT v had
  obtain ⟨hj, hp⟩ := hc 0 (mem_of_mem_nhds hD) (by simp)
  have hp' := (hc ((2 : ℝ)⁻¹ • Λ) hh (by simp [hv])).2
  have hj' := (hc Λ hΛ hv).1
  rw [chamber, chamber, hj, hp, hj', hp', Ring.inverse_mul (Or.inr C.isUnit),
    Ring.inverse_unit, ← mul_assoc, Units.mul_inv_cancel_right, ContinuousLinearMap.inverse_equiv_comp]
  congr 1
  ext x
  simp

omit [FiniteDimensional ℂ H] in
private theorem commute_inverse {A B : H →L[ℂ] H} (hc : Commute A B) :
    Commute (Ring.inverse A) B := by
  by_cases hu : IsUnit A
  · obtain ⟨u, rfl⟩ := hu
    rw [Ring.inverse_unit]
    exact hc.units_inv_left
  · rw [Ring.inverse_non_unit _ hu]
    exact Commute.zero_left _

omit [FiniteDimensional ℂ H] in
include h in
private theorem commute_weight [NeBot (𝓝[regular R a] 0)]
    (hw : Tendsto (weightedSum R a (chamber a J J')) (𝓝[regular R a] 0) (𝓝 (weight R a J J')))
    (B : H →L[ℂ] H) (B' : ∀ S, K S →L[ℂ] K S)
    (hb : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a,
      (J S Λ).comp B = (B' S).comp (J S Λ) ∧
      (J' S Λ).comp (B' S) = B.comp (J' S Λ)) : Commute (weight R a J J') B := by
  have hc : IsClosed {T : H →L[ℂ] H | Commute T B} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  apply hc.mem_of_tendsto hw
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hb, (half_tendsto a).eventually hb] with Λ hΛ hh
  refine Commute.sum_left (parabolics R a) _ _ (fun S hS => Commute.smul_left ?_ _)
  have hp (t : StrongDual ℝ a) (ht : (J S t).comp B = (B' S).comp (J S t) ∧
      (J' S t).comp (B' S) = B.comp (J' S t)) : Commute (product a J J' S t) B := by
    show product a J J' S t * B = B * product a J J' S t
    ext x
    change J' S t (J S t (B x)) = B (J' S t (J S t x))
    rw [show J S t (B x) = B' S (J S t x) from DFunLike.congr_fun ht.1 x]
    exact DFunLike.congr_fun ht.2 (J S t x)
  have h0 := hb.self_of_nhds S hS
  refine ((hp 0 h0).mul_left (commute_inverse (hp _ (hh S hS)))).mul_left ?_
  apply ContinuousLinearMap.ext
  intro x
  change (J S 0).inverse (J S Λ (B x)) = B ((J S 0).inverse (J S Λ x))
  apply (h.base S hS).1.inverse_apply_eq.mpr
  have he (y : H) : J S 0 (B y) = B' S (J S 0 y) := DFunLike.congr_fun h0.1 y
  rw [he, (h.base S hS).1.self_apply_inverse]
  exact DFunLike.congr_fun (hΛ S hS).1 x

private def traceAgainst (U : H →L[ℂ] H) : StrongDual ℂ (H →L[ℂ] H) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => weightedBlock T U
      map_add' := by
        intro S T
        unfold weightedBlock
        rw [ContinuousLinearMap.add_comp]
        exact map_add (LinearMap.trace ℂ H) (S.comp U).toLinearMap (T.comp U).toLinearMap
      map_smul' := by
        intro c S
        unfold weightedBlock
        rw [ContinuousLinearMap.smul_comp]
        exact map_smul (LinearMap.trace ℂ H) c (S.comp U).toLinearMap }

end RegularWeight

open RegularWeight BanachWeight in
/-- The half-shift weight exists at a regular base point, commutes with the common
endomorphisms of the data and gives the scalar weighted trace. -/
theorem regularWeight : RegularWeightStatement.{u,v,w} := by
  intro E _ _ _ R a hR ha H _ _ _ K _ _ J J' h
  have := FiniteDimensional.complete ℂ H
  have : NeBot (𝓝[regular R a] 0) :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hR ha 0)
  have hg := germ h
  obtain ⟨F, hF, he, ht, hL⟩ := banachWeight R a hR ha (chamber a J J') hg
  have hw : RegularWeight.weight R a J J' = F 0 := ht.limUnder_eq
  have hw' := hw.symm ▸ ht
  refine ⟨chamber_zero h, hg, ⟨F, hF, hw.symm, he⟩, hw', ?_, commute_weight h hw'⟩
  intro U
  rw [hw]
  exact hL (traceAgainst U)

end Langlands.Stabilization.Local.WeightedReal
