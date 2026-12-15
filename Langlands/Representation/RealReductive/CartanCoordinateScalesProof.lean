import Langlands.Representation.RealReductive.CartanCoordinateScalesStatement
import Mathlib.Topology.Instances.Matrix

open Module Langlands.RealReductive.AdjointEnd
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra completeSpace

namespace CoordinateScales

private lemma uniform {ι : Type} [Finite ι] {𝕜 : Type} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedSpace 𝕜 ℂ] (f : ι → V →ₗ[𝕜] ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖f i x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun i => ‖(f i).toContinuousLinearMap‖)
  exact ⟨max C 0, le_max_right _ _, fun i x => ((f i).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((hC i).trans (le_max_left _ _)) (norm_nonneg _))⟩

private lemma conjugate {E : Type*} [NormedRing E] {K M T : Eˣ} {C X : ℝ}
    (hK : ‖K.val‖ ≤ C) (hi : ‖(K⁻¹).val‖ ≤ C) (hM : ‖M.val‖ ≤ X)
    (he : K * T = M * K) : ‖T.val‖ ≤ C ^ 2 * X := by
  have ht : T = K⁻¹ * (M * K) := by rw [← he, inv_mul_cancel_left]
  have hC := (norm_nonneg _).trans hK
  have hX := (norm_nonneg _).trans hM
  rw [ht, Units.val_mul, Units.val_mul]
  refine (norm_mul_le _ _).trans ?_
  calc
    _ ≤ C * (X * C) := mul_le_mul hi ((norm_mul_le _ _).trans
      (mul_le_mul hM hK (norm_nonneg _) hX)) (norm_nonneg _) hC
    _ = _ := by ring

private lemma logs (F B : ℝ) (hf : 1 ≤ F) :
    ∃ D : ℕ, ∀ (n : ℕ) (s : ℝ), s ≤ F * Real.exp (B * (n+1 : ℝ)) →
      1 ≤ F * Real.exp (B * (n+1 : ℝ)) * s →
      0 < s ∧ |Real.log s| ≤ D * (n+1 : ℝ) := by
  obtain ⟨D, hD⟩ := exists_nat_ge (F+B)
  refine ⟨D, fun n s h₁ h₂ => ?_⟩
  have hf' : 0 < F := zero_lt_one.trans_le hf
  have he : F * Real.exp (B * (n+1 : ℝ)) ≤ Real.exp (D * (n+1 : ℝ)) := by
    apply le_trans (mul_le_mul_of_nonneg_right (show F ≤ Real.exp F by
      linarith [Real.add_one_le_exp F]) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg hf'.le (Nat.cast_nonneg (α := ℝ) n)]
  have hs : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans_le h₂) (by positivity)
  refine ⟨hs, abs_le.mpr ⟨(Real.le_log_iff_exp_le hs).mpr ?_,
    (Real.log_le_iff_le_exp hs).mpr (h₁.trans he)⟩⟩
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [mul_comm s]
  exact h₂.trans (mul_le_mul_of_nonneg_right he hs.le)

end CoordinateScales

open CoordinateScales

set_option maxHeartbeats 1000000 in
theorem cartanCoordinateScales (A : Type u) [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] (L : Type v) [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L] :
    CartanCoordinateScalesStatement A L := by
  let E := Module.End ℂ L
  intro S hS m k r d a φ b j σ B c hB hc
  have hd : Continuous (fun K : Eˣ => LinearMap.det K.val) := by
    simp_rw [← LinearMap.det_toMatrix a]
    exact ((LinearMap.toMatrix a a).toLinearMap.continuous_of_finiteDimensional.comp
      Units.continuous_val).matrix_det
  obtain ⟨U, hU⟩ := hS.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨V, hV⟩ := hS.exists_bound_of_continuousOn Units.continuous_val.continuousOn
  obtain ⟨W, hW⟩ := hS.exists_bound_of_continuousOn
    (Units.continuous_val.comp continuous_inv).continuousOn
  let R := max (max V W) 1
  have hR : 1 ≤ R := le_max_right _ _
  have hK (K) (hk : K ∈ S) : ‖K.val‖ ≤ R :=
    (hV K hk).trans ((le_max_left V W).trans (le_max_left _ _))
  have hi (K) (hk : K ∈ S) : ‖(K⁻¹).val‖ ≤ R :=
    (hW K hk).trans ((le_max_right V W).trans (le_max_left _ _))
  obtain ⟨Y, hY, hy⟩ := uniform (fun i => (a.coord (j i)).comp b)
  obtain ⟨Z, hZ, hz⟩ := uniform (fun i => (a.coord i).comp (LinearMap.applyₗ (a i)))
  obtain ⟨P, hP, hp⟩ := uniform (fun z : Fin m × Fin m => φ z.1 z.2)
  let C := max 1 (max U (Y * R))
  have hC : 1 ≤ C := le_max_left _ _
  let F := max (max C (c * (1 + R ^ 2))) (max (Z * R ^ 2) (max P (m * P)))
  have hcf : C ≤ F := (le_max_left _ _).trans (le_max_left _ _)
  have hf := hC.trans hcf
  obtain ⟨D, hD⟩ := logs F B hf
  refine ⟨C, D, hC, fun K hk => (hU K hk).trans
    ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro n u M K N T p δ X hu hui hm hmi hk hn he hparam hδ
  have hx : 1 ≤ X := Real.one_le_exp (by positivity)
  have hx0 := zero_le_one.trans hx
  have hT := conjugate (hK _ hk) (hi _ hk) hm he
  have hTi := conjugate (K := K) (T := T⁻¹) (M := M⁻¹) (hK _ hk) (hi _ hk) hmi (by
    rw [← mul_left_cancel_iff (a := M), ← mul_assoc, ← he, mul_assoc, mul_inv_cancel,
      mul_one, ← mul_assoc, mul_inv_cancel, one_mul])
  have hlarge : 1 ≤ F * X := one_le_mul_of_one_le_of_one_le hf hx
  have hdiag (T : E) (ht : ‖T‖ ≤ R ^ 2 * X) (i) : ‖a.repr (T (a i)) i‖ ≤ F * X := by
    refine (hz i T).trans ((mul_le_mul_of_nonneg_left ht hZ).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hx0
  have ht (t) : ‖δ t‖ ≤ F * X ∧ 1 ≤ F * X * ‖δ t‖ := by
    rcases hδ t with ⟨i, hi', hi''⟩ | ⟨i, l, hl, hl'⟩
    · refine ⟨hi' ▸ hdiag _ hT i, ?_⟩
      have hh := congrArg norm hi''
      rw [norm_mul, norm_one, mul_comm] at hh
      exact hh.ge.trans (mul_le_mul_of_nonneg_right (hdiag _ hTi i) (norm_nonneg _))
    · have hpf : max P (m * P) ≤ F := (le_max_right _ _).trans (le_max_right _ _)
      constructor
      · rw [hl]
        exact (hp (i,l) u.val).trans (mul_le_mul ((le_max_left _ _).trans hpf) hu
          (norm_nonneg _) (zero_le_one.trans hf))
      · refine hl'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (mul_le_mul_of_nonneg_left ((hp (l,i) (u⁻¹).val).trans
          (mul_le_mul_of_nonneg_left hui hP)) (Nat.cast_nonneg _)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hpf) hx0
  let s : Fin k ⊕ Fin k ⊕ Fin r → ℝ := Sum.elim (fun _ => C)
    (Sum.elim (fun i => max 1 ‖p i‖) (fun t => ‖δ t‖))
  have hs (i) : s i ≤ F * X ∧ 1 ≤ F * X * s i := by
    rcases i with i | (i | t)
    · exact ⟨hcf.trans (le_mul_of_one_le_right (zero_le_one.trans hf) hx),
        one_le_mul_of_one_le_of_one_le hlarge hC⟩
    · refine ⟨max_le hlarge ((hparam i).trans ?_),
        one_le_mul_of_one_le_of_one_le hlarge (le_max_left _ _)⟩
      calc
        _ ≤ c * (X + R ^ 2 * X) := mul_le_mul_of_nonneg_left (add_le_add hx hT) hc.le
        _ = c * (1 + R ^ 2) * X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hx0
    · exact ht t
  have hlog (i) := hD n (s i) (hs i).1 (hs i).2
  refine ⟨s ∘ σ, fun i => (hlog (σ i)).1, fun i => (hlog (σ i)).2, ?_, ?_⟩
  · intro i
    simp only [Function.comp_apply]
    rcases σ i with l | (l | t)
    · rw [Sum.elim_inl, norm_neg]
      exact (hy l N.val).trans ((mul_le_mul_of_nonneg_left (hK N hn) hY).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact le_max_right _ _
    · exact le_rfl
  · simp only [Function.comp_apply, σ.prod_comp, Fintype.prod_sum_type, s, Sum.elim_inl,
      Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

end Langlands.RealReductive
