import Langlands.Analysis.SegmentLogarithm
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Invariant cutoffs for the segment logarithm -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open Module Filter Set Polynomial
open scoped ContDiff Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- The non-leading characteristic coefficients of multiplication by `-x`. -/
def negativeRegularCoeffs (x : A) : Fin (finrank ℝ A) → ℝ :=
  fun i => (Algebra.lmul ℝ A (-x)).charpoly.coeff i.val

theorem negativeRegularCoeffs_map (e : A ≃ₐ[ℝ] A) (x : A) :
    negativeRegularCoeffs (e x) = negativeRegularCoeffs x := by
  have he : Algebra.lmul ℝ A (-(e x)) = e.toLinearEquiv.conj (Algebra.lmul ℝ A (-x)) := by
    ext y
    change -(e x) * y = e ((-x) * e.symm y)
    rw [map_mul, map_neg, AlgEquiv.apply_symm_apply]
  funext i
  rw [negativeRegularCoeffs, negativeRegularCoeffs, he, LinearEquiv.charpoly_conj]

@[simp] theorem negativeRegularCoeffs_zero : negativeRegularCoeffs (0 : A) = 0 := by
  funext i
  simp [negativeRegularCoeffs, coeff_X_pow, i.isLt.ne]

theorem isNilpotent_of_negativeRegularCoeffs_eq_zero {x : A} (hx : negativeRegularCoeffs x = 0) :
    IsNilpotent x := by
  let T := Algebra.lmul ℝ A (-x)
  have he : T.charpoly = X ^ finrank ℝ A := by
    ext i
    rw [coeff_X_pow]
    rcases lt_trichotomy i (finrank ℝ A) with h|h|h
    · simp only [h.ne, ↓reduceIte]
      exact congrFun hx ⟨i,h⟩
    · subst i
      simp only [← T.charpoly_natDegree, ite_true]
      exact T.charpoly_monic
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [T.charpoly_natDegree])]
      simp [h.ne']
  have h := T.aeval_self_charpoly
  rw [he, map_pow, aeval_X] at h
  have hn : IsNilpotent (-x) := by
    refine ⟨finrank ℝ A, Algebra.lmul_injective (R := ℝ) ?_⟩
    rw [map_pow, map_zero]
    exact h
  simpa only [neg_neg] using hn.neg

private theorem coeff_eq_minors {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    M.charpoly.coeff i.val =
      (-1) ^ (n-i.val) * ∑ s ∈ Finset.univ.powersetCard (n-i.val),
        (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by
  have h := M.charpoly_coeff_eq_sum_minors (n-i.val) (by simp)
  rwa [Fintype.card_fin, Nat.sub_sub_self i.isLt.le] at h

theorem negativeRegularCoeffs_smul (t : ℝ) (x : A) (i : Fin (finrank ℝ A)) :
    negativeRegularCoeffs (t • x) i =
      t ^ (finrank ℝ A - i.val) * negativeRegularCoeffs x i := by
  let b := Module.finBasis ℝ A
  unfold negativeRegularCoeffs
  rw [← smul_neg, map_smul, ← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix (Algebra.lmul ℝ A (-x)) b,
    map_smul, coeff_eq_minors, coeff_eq_minors, mul_left_comm (t ^ _), Finset.mul_sum _ _ (t ^ _)]
  apply congrArg ((-1 : ℝ) ^ (finrank ℝ A - i.val) * ·)
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.det_smul, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]

theorem norm_negativeRegularCoeffs_smul_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : A) :
    ‖negativeRegularCoeffs (t • x)‖ ≤ ‖negativeRegularCoeffs x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [negativeRegularCoeffs_smul, norm_mul, norm_pow, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)).trans (norm_le_pi_norm _ i)

theorem contDiff_negativeRegularCoeffs : ContDiff ℝ ∞ (negativeRegularCoeffs (A := A)) := by
  let b := Module.finBasis ℝ A
  let M := fun x : A => LinearMap.toMatrix b b (Algebra.lmul ℝ A (-x))
  have he (i j : Fin (finrank ℝ A)) : ContDiff ℝ ∞ (fun x => M x i j) := by
    let L := (b.coord i).comp (LinearMap.mulRight ℝ (b j))
    simp only [M, LinearMap.toMatrix_apply]
    exact L.toContinuousLinearMap.contDiff.comp contDiff_id.neg
  refine contDiff_pi.mpr fun i => ?_
  simp only [negativeRegularCoeffs, ← LinearMap.charpoly_toMatrix _ b, coeff_eq_minors]
  refine contDiff_const.mul (ContDiff.sum fun s _ => ?_)
  simp only [Matrix.det_apply', Matrix.submatrix_apply]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun j _ => he _ _)

private theorem isUnit_one_add_of_small_sum {x : A} (hx : (∑ i, negativeRegularCoeffs x i) + 1 ≠ 0) :
    IsUnit (1 + x) := by
  let T := Algebra.lmul ℝ A (-x)
  have he : T.charpoly.eval 1 ≠ 0 := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, T.charpoly_natDegree]
    have ht : T.charpoly.coeff (finrank ℝ A) = 1 := by
      rw [← T.charpoly_natDegree]
      exact T.charpoly_monic
    simp only [ht, one_pow, mul_one, ← Fin.sum_univ_eq_sum_range]
    exact hx
  rw [LinearMap.eval_charpoly, map_one] at he
  rw [← Algebra.lmul_isUnit_iff (R := ℝ), LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simpa only [T, map_add, map_one, map_neg, sub_neg_eq_add] using he

theorem exists_segmentLogDomain_radius (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] : ∃ δ : ℝ, 0 < δ ∧
      ∀ a : A, ‖negativeRegularCoeffs (a-1)‖ < δ → a ∈ segmentLogDomain A := by
  let F (c : Fin (finrank ℝ A) → ℝ) := (∑ i, c i) + 1
  have h : Continuous F := by unfold F; fun_prop
  have h0 : F 0 ≠ 0 := by simp [F]
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((isOpen_ne_fun h continuous_const).mem_nhds h0)
  refine ⟨δ,hδ,?_⟩
  intro a ha t ht
  apply isUnit_one_add_of_small_sum
  apply hd
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_negativeRegularCoeffs_smul_le ht _).trans_lt ha

/-- On a closed cone meeting the nilpotent set only at zero, small
characteristic coefficients force small norm. -/
theorem exists_negativeRegularCoeffs_bound {S : Set A} (hS : IsClosed S)
    (hc : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t • x ∈ S) (hn : ∀ x ∈ S, IsNilpotent x → x = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ S, ‖negativeRegularCoeffs x‖ < δ → ‖x‖ < ε := by
  let K := Metric.sphere (0 : A) ε ∩ S
  have hK : IsCompact K := (isCompact_sphere (0 : A) ε).inter_right hS
  have hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, δ ≤ ‖negativeRegularCoeffs y‖ := by
    rcases K.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn h contDiff_negativeRegularCoeffs.continuous.norm.continuousOn
    refine ⟨_, norm_pos_iff.mpr ?_, fun y hy => hmin hy⟩
    intro he
    have hz' : ‖z‖ = ε := by simpa [Metric.mem_sphere] using hz.1
    rw [hn z hz.2 (isNilpotent_of_negativeRegularCoeffs_eq_zero he), norm_zero] at hz'
    exact hε.ne hz'
  obtain ⟨δ,hδ,hl⟩ := hpos
  refine ⟨δ,hδ,?_⟩
  intro x hx hsmall
  by_contra! hle
  have hxn := hε.trans_le hle
  have ht := div_pos hε hxn
  have hmem : (ε / ‖x‖) • x ∈ K := by
    refine ⟨?_,hc x hx _ ht⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
      div_mul_cancel₀ _ hxn.ne']
  exact (not_le.mpr hsmall) ((hl _ hmem).trans
    (norm_negativeRegularCoeffs_smul_le ⟨ht.le,(div_le_one hxn).mpr hle⟩ x))

/-- An automorphism-invariant smooth cutoff for the segment logarithm. Its
closed support can be made arbitrarily small on the translate of `S` by one. -/
theorem exists_segmentLog_cutoff {S : Set A} (hS : IsClosed S)
    (hc : ∀ x ∈ S, ∀ t : ℝ, 0 < t → t • x ∈ S) (hn : ∀ x ∈ S, IsNilpotent x → x = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ χ : A → ℝ, ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 1] 1 ∧
      (∀ (e : A ≃ₐ[ℝ] A) (x : A), χ (e x) = χ x) ∧ tsupport χ ⊆ segmentLogDomain A ∧
      ∀ x ∈ tsupport χ, x - 1 ∈ S → ‖x-1‖ < ε := by
  obtain ⟨δ,hδ,hd⟩ := exists_negativeRegularCoeffs_bound hS hc hn hε
  obtain ⟨r,hr,hlog⟩ := exists_segmentLogDomain_radius A
  let ρ := min δ r
  have hρ : 0 < ρ := lt_min hδ hr
  let F (x : A) := negativeRegularCoeffs (x-1)
  have hF : ContDiff ℝ ∞ F := contDiff_negativeRegularCoeffs.comp (contDiff_id.sub contDiff_const)
  let b : ContDiffBump (0 : Fin (finrank ℝ A) → ℝ) :=
    ⟨ρ/2/2, ρ/2, half_pos (half_pos hρ), half_lt_self (half_pos hρ)⟩
  have hs : ∀ x ∈ tsupport (fun y => b (F y)), ‖F x‖ < ρ := by
    have hsub : tsupport (fun y => b (F y)) ⊆ F ⁻¹' tsupport b :=
      closure_minimal (fun y hy => subset_tsupport b hy) ((isClosed_tsupport b).preimage hF.continuous)
    intro x hx
    have hbx : F x ∈ tsupport b := hsub hx
    rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hbx
    exact hbx.trans_lt (half_lt_self hρ)
  refine ⟨fun x => b (F x), b.contDiff.comp hF, ?_, ?_, ?_, ?_⟩
  · have h0 : F 1 = 0 := by simp [F]
    exact b.eventuallyEq_one.comp_tendsto (h0 ▸ hF.continuous.tendsto 1 : Tendsto F (𝓝 1) (𝓝 0))
  · intro e x
    dsimp only [F]
    rw [← negativeRegularCoeffs_map e (x - 1), map_sub, map_one]
  · exact fun ⦃x⦄ hx => hlog x ((lt_min_iff.mp (hs x hx)).2)
  · exact fun x hx h => hd _ h ((lt_min_iff.mp (hs x hx)).1)

end Langlands.Analysis
