import Langlands.Stabilization.Local.ChamberInversion
import Langlands.Stabilization.Local.ShiftedCoefficientProof
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Chamber directions and finite support of inversion

A linear form given by the point of a shifted chamber nearest to the origin is
a direction for the chamber. Multiples of a direction eventually satisfy the
inequalities for the coroot poles, and the coefficient theorem for binomial
denominators then gives finiteness and independence of the chamber sum. -/

noncomputable section
open Classical MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Chamber

open GMFamily Spectral
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E} {Λ : AddSubgroup a}

/-- Every chamber has a direction, given by the inner product with the point of
minimal norm of a closed convex region inside the chamber. -/
theorem exists_direction (P : parabolics R a) : ∃ w, Direction P w := by
  obtain ⟨p,hp,he⟩ := mem_parabolics_iff.mp P.property
  let K := {y : a | ∀ r ∈ P.val, ⟪r,p⟫ ≤ ⟪r,(y : E)⟫}
  have hne : K.Nonempty := ⟨⟨p,hp.1⟩, fun _ _ => le_rfl⟩
  have hclosed : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)
  have hconv : Convex ℝ K := by
    intro x hx y hy s t hs ht hst r hr
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      _ = (s+t)*⟪r,p⟫ := by rw [hst, one_mul]
      _ ≤ _ := by rw [add_mul]; gcongr; exact hx r hr; exact hy r hr
  obtain ⟨v,hv,hm⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv 0
  refine ⟨innerₗ a v, ?_, ?_⟩
  · intro r hr
    change 0 < ⟪v,restrictedRoot a r⟫
    rw [real_inner_comm, inner_restrictedRoot_subtype]
    exact lt_of_lt_of_le (mem_posSet.mp (he ▸ hr)).2 (hv r hr)
  · intro x hx
    have hmem : v + x ∈ K := by
      intro r hr
      rw [Submodule.coe_add, inner_add_right]
      exact (hv r hr).trans (le_add_of_nonneg_right (hx r hr).le)
    have hn := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hm _ hmem
    rw [zero_sub, add_sub_cancel_left, inner_neg_left, neg_nonpos] at hn
    exact hn

private theorem nonzero_on_ray (neg : ∀ r ∈ R, -r ∈ R) {P : parabolics R a}
    {w : a →ₗ[ℝ] ℝ} (hw : Direction P w) {r : E} (hr : r ∈ R)
    (hne : restrictedRoot a r ≠ 0) : w (restrictedRoot a r) ≠ 0 := by
  obtain ⟨p,hp,he⟩ := mem_parabolics_iff.mp P.property
  rcases (hp.2 r hr hne).lt_or_gt with hn|hp'
  · have hneg : -r ∈ P.val := by
      rw [he, mem_posSet, inner_neg_left]
      exact ⟨neg r hr, neg_pos.mpr hn⟩
    have hn' := hw.1 (-r) hneg
    unfold restrictedRoot at hn' ⊢
    rw [map_neg, map_neg, neg_pos] at hn'
    exact hn'.ne
  · exact (hw.1 r (by rw [he, mem_posSet]; exact ⟨hr,hp'⟩)).ne'

private theorem eventually_deep (neg : ∀ r ∈ R, -r ∈ R) {L : List (↥Λ × ℂ)}
    (hL : OnCorootRays (fun r : R => restrictedRoot a r) L) {P : parabolics R a}
    {w : a →ₗ[ℝ] ℝ} (hw : Direction P w) : ∀ᶠ t : ℝ in atTop, DeepShift w (t • w) L := by
  induction L with
  | nil => exact Eventually.of_forall fun _ _ hp => by simp at hp
  | cons p L ih =>
    have htail := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨hn,r,s,hs,he⟩ := hL p List.mem_cons_self
    change (p.1 : a) = s • restrictedRoot a r at he
    have hr : restrictedRoot a (r : E) ≠ 0 := by
      intro hz
      exact hn (Subtype.ext (by rw [he,hz,smul_zero]; rfl))
    have hv : w p.1 ≠ 0 := by
      rw [he,map_smul,smul_eq_mul]
      exact mul_ne_zero hs.ne' (nonzero_on_ray neg hw r.property hr)
    filter_upwards [htail, eventually_gt_atTop (Real.log ‖p.2‖ / w p.1)] with t ht ht'
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · by_cases hc : q.2 = 0
      · exact Or.inl hc
      have hc' := norm_pos_iff.mpr hc
      right
      rw [LinearMap.smul_apply, smul_eq_mul]
      rcases hv.lt_or_gt with hneg|hpos
      · exact Or.inr ⟨hneg, (Real.lt_log_iff_exp_lt hc').mp ((div_lt_iff_of_neg hneg).mp ht')⟩
      · exact Or.inl ⟨hpos, (Real.log_lt_iff_lt_exp hc').mp ((div_lt_iff₀ hpos).mp ht')⟩
    · exact ht q hq

/-- Directions exist, their large multiples are admissible shifts, and the
chamber sum is finite and independent of the admissible shifts. -/
theorem chamberInversion : ChamberInversionStatement.{u} := by
  intro E _ _ _ R a neg
  refine ⟨exists_direction, ?_⟩
  intro Λ L hL
  refine ⟨fun _ _ hw => eventually_deep neg hL hw, ?_⟩
  intro σ _ _ ω w ν ν' φ y h hω hw hd hd' hφ
  have hc (P : parabolics R a) :=
    (shiftedCoefficient Λ h σ (w P) (ν P) (ν' P) L (hd P) (hd' P)).2.2 φ y hφ
  have he : summand σ ω ν φ = summand σ ω ν' φ := by
    funext x P
    exact congrArg ((ω P x : ℂ) * ·) (congrFun (hc P).1 x)
  refine ⟨?_, he, by unfold chamberSum; rw [he]⟩
  have hs (P : parabolics R a) : {x : Λ | summand σ ω ν φ x P ≠ 0}.Finite := by
    obtain ⟨z,hz⟩ := hω.support P
    apply ((hc P).2 (w P z)).subset
    intro x hx
    change summand σ ω ν φ x P ≠ 0 at hx
    unfold summand at hx
    have hp := hz x (fun h0 => hx (by rw [h0, Complex.ofReal_zero, zero_mul]))
    have hl := (hw P).2 _ hp
    rw [map_sub, sub_nonneg] at hl
    exact ⟨hl, right_ne_zero_of_mul hx⟩
  simpa only [← Set.ofPred_exists] using Set.finite_iUnion hs

end Langlands.Stabilization.Local.Chamber
