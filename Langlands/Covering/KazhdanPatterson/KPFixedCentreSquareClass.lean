import Langlands.TraceFormula.HilbertSumIntertwinerDominationProof

/-! # Separation of square norms with complex coefficients -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.TraceFormula

/-- A common test space with simultaneous translations on Hilbert space columns.
A nonzero intertwiner must preserve the square norm function of the type. -/
def IsKPSquareSystem {I T : Type} (q : I → T → ℂ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : AddCommGroup T) (_ : Module ℂ T)
    (H : I → Type) (_ : ∀ i, NormedAddCommGroup (H i)) (_ : ∀ i, InnerProductSpace ℂ (H i))
    (_ : ∀ i, CompleteSpace (H i)) (σ : ∀ i, G →* (H i →L[ℂ] H i))
    (κ : I → Type) (u : ∀ i, T →ₗ[ℂ] lp (fun _ : κ i => H i) 2),
    (∀ i g x, ‖σ i g x‖ = ‖x‖) ∧
    (∀ g t, ∃ t', ∀ i k, u i t' k = σ i g (u i t k)) ∧
    (∀ i, u i ≠ 0) ∧ (∀ i t, q i t = (‖u i t‖ : ℂ) ^ 2) ∧
    ∀ i j (A : H i →L[ℂ] H j), A ≠ 0 →
      (∀ g x, A (σ i g x) = σ j g (A x)) → q i = q j

private theorem column_norm {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    (x : lp E 2) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (by norm_num) x

private theorem square_bound {C : ℂ} (hC : C ≠ 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ‖C‖ * x ^ 2 ≤ y ^ 2) : x ≤ (Real.sqrt ‖C‖)⁻¹ * y := by
  have hp := Real.sqrt_pos_of_pos (norm_pos_iff.mpr hC)
  apply (le_inv_mul_iff₀ hp).2
  apply (sq_le_sq₀ (mul_nonneg hp.le hx) hy).mp
  rwa [mul_pow, Real.sq_sqrt (norm_nonneg _)]

set_option maxHeartbeats 1400000 in
/-- A vanishing absolutely convergent combination of the square norms vanishes
coefficientwise after grouping indices with identical square norm functions. -/
theorem IsKPSquareSystem.hasSum {I T : Type} {q : I → T → ℂ} (hq : IsKPSquareSystem q)
    {c : I → ℂ} (h : ∀ t, HasSum (fun i => c i * q i t) 0) (j : I) :
    HasSum (fun i : {i // q i = q j} => c i.val) 0 := by
  classical
  obtain ⟨G, gG, aT, mT, H, nH, iH, cH, σ, κ, u, hσ, ht, hu, heq, hint⟩ := hq
  let _ := gG
  let _ := aT
  let _ := mT
  let _ := nH
  let _ := iH
  let _ := cH
  let J := {i | q i = q j}
  have he (i : J) : q i.val = q j := i.property
  obtain ⟨t₀, ht₀⟩ : ∃ t, u j t ≠ 0 := by
    by_contra! hzero
    exact hu j (LinearMap.ext hzero)
  have hs : Summable (fun i : J => c i.val) := by
    have hne : q j t₀ ≠ 0 := by rw [heq]; exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr ht₀))
    have hs := (h t₀).summable.subtype (· ∈ J)
    change Summable (fun i : J => c i.val * q i.val t₀) at hs
    simp_rw [he] at hs
    simpa only [mul_assoc, mul_inv_cancel₀ hne, mul_one] using hs.mul_right (q j t₀)⁻¹
  let C := ∑' i : J, c i.val
  suffices C = 0 by exact this ▸ hs.hasSum
  by_contra hC
  have hcomp (t : T) : HasSum (fun i : ↥(Jᶜ) => c i.val * q i.val t) (-(C * q j t)) := by
    have hp := (h t).summable.tsum_subtype_add_tsum_subtype_compl J
    have hj : (∑' i : J, c i.val * q i.val t) = C * q j t := by
      simp_rw [he]
      rw [tsum_mul_right]
    rw [hj, (h t).tsum_eq] at hp
    rw [← eq_neg_of_add_eq_zero_right hp]
    exact ((h t).summable.subtype (· ∈ Jᶜ)).hasSum
  let L := Σ i : ↥(Jᶜ), κ i.val
  let W : L → Type := fun l => H l.1.val
  let p (t : T) (l : L) : W l := (Real.sqrt ‖c l.1.val‖ : ℂ) • u l.1.val t l.2
  have hrow (t : T) (i : ↥(Jᶜ)) :
      HasSum (fun k => ‖p t ⟨i,k⟩‖ ^ 2) ‖c i.val * q i.val t‖ := by
    simp only [p, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (norm_nonneg _), heq, norm_mul, norm_pow,
      Real.norm_of_nonneg (norm_nonneg _)]
    exact (column_norm (u i.val t)).mul_left _
  have habs (t : T) := summable_norm_iff.mpr (hcomp t).summable
  have hp (t : T) : Summable (fun l => ‖p t l‖ ^ 2) := by
    apply (summable_sigma_of_nonneg fun l => sq_nonneg ‖p t l‖).2
    refine ⟨fun i => (hrow t i).summable, ?_⟩
    simp_rw [fun i => (hrow t i).tsum_eq]
    exact habs t
  let v : T →ₗ[ℂ] lp W 2 :=
    { toFun t := ⟨p t, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hp t)⟩
      map_add' t s := lp.ext (funext fun l => by
        change p (t + s) l = p t l + p s l
        simp only [p, map_add, lp.coeFn_add, Pi.add_apply, smul_add])
      map_smul' a t := lp.ext (funext fun l => by
        change p (a • t) l = a • p t l
        simp only [p, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_comm _ a]) }
  have hdom (t : T) : ‖C‖ * ‖u j t‖ ^ 2 ≤ ‖v t‖ ^ 2 := calc
    _ = ‖-(C * q j t)‖ := by simp [heq]
    _ ≤ ∑' i : ↥(Jᶜ), ‖c i.val * q i.val t‖ := by
      rw [← (hcomp t).tsum_eq]
      exact norm_tsum_le_tsum_norm (habs t)
    _ = ‖v t‖ ^ 2 := by
      rw [← (column_norm (v t)).tsum_eq]
      exact ((hp t).tsum_sigma' (fun i => (hrow t i).summable) |>.trans
        (tsum_congr fun i => (hrow t i).tsum_eq)).symm
  apply ht₀
  refine lp.ext (funext fun k => ?_)
  let w : T →ₗ[ℂ] H j :=
    { toFun t := u j t k
      map_add' t s := by rw [map_add]; rfl
      map_smul' a t := by rw [map_smul]; rfl }
  have hw : w = 0 := by
    refine hilbertSumIntertwinerDomination G L W (fun l => σ l.1.val) (fun l => hσ l.1.val)
      (H j) (σ j) (fun l A hA => Classical.byContradiction fun hne =>
        l.1.property (hint _ j A hne hA)) T v w ?_ ⟨(Real.sqrt ‖C‖)⁻¹, fun t => ?_⟩
    · intro g t
      obtain ⟨s, hs⟩ := ht g t
      refine ⟨s, fun l => ?_, hs j k⟩
      change p s l = σ l.1.val g (p t l)
      simp only [p, hs, map_smul]
    · exact (lp.norm_apply_le_norm (by norm_num) (u j t) k).trans
        (square_bound hC (norm_nonneg _) (norm_nonneg _) (hdom t))
  exact congrArg (fun r : T →ₗ[ℂ] H j => r t₀) hw

end Langlands.KazhdanPatterson
