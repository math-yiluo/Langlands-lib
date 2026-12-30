import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Height
import Langlands.GroupScheme.MatrixRepresentation.CharacterSpanEmbedding

/-! # Heights and logarithms of simultaneous eigenvalues -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.TorusGrowth

open Matrix HarishChandraSchwartz GroupScheme.MatrixRepresentation

universe u v

variable {K : Type u} [NormedField K] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
private theorem image_ne_zero (B : GL n K) {v : n → K} (hv : v ≠ 0) :
    (B : Matrix n n K) *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have he := congrArg (fun w => (↑B⁻¹ : Matrix n n K) *ᵥ w) h
  simpa only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_mulVec, mulVec_zero] using he

variable [IsUltrametricDist K]

/-- A maximal coordinate of an eigenvector bounds the eigenvalue using the entry norm. -/
private theorem norm_eigen_le (A : GL n K) {v : n → K} (hv : v ≠ 0) {d : K}
    (he : (A : Matrix n n K) *ᵥ v = d • v) : ‖d‖ ≤ glNorm A := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    Finset.univ_nonempty
  have hp : 0 < ‖v i‖ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact (norm_pos_iff.mpr (show v j ≠ 0 from hj)).trans_le (hi j (Finset.mem_univ j))
  apply le_of_mul_le_mul_right _ hp
  rw [← norm_mul, ← smul_eq_mul, ← Pi.smul_apply, ← he]
  change ‖∑ j, (A : Matrix n n K) i j * v j‖ ≤ _
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (glNorm_nonneg A) hp.le)
  intro j hj
  rw [norm_mul]
  exact mul_le_mul (norm_le_glNorm A i j) (hi j hj) (norm_nonneg _) (glNorm_nonneg _)

private theorem conjugate_eigen_le (B A : GL n K) {v : n → K} (hv : v ≠ 0) {d : K}
    (he : (A : Matrix n n K) *ᵥ v = d • v) :
    ‖d‖ ≤ glNorm (B * A * B⁻¹) := by
  apply norm_eigen_le _ (image_ne_zero B hv)
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul,
    ← mulVec_mulVec, he, mulVec_smul]

/-- In the fixed basis, an upper bound for all logarithms controls every entry. -/
private theorem entry_le (A : GL n K) (b : Module.Basis n K (n → K)) (d : n → K)
    (he : ∀ i, (A : Matrix n n K) *ᵥ b i = d i • b i)
    (hd : ∀ i, ‖d i‖ ≤ Real.exp 1) :
    entryNorm (A : Matrix n n K) ≤
      glNorm (basisCoordinateGL b) * Real.exp 1 * glNorm (basisCoordinateGL b) := by
  let U := basisCoordinateGL b
  have hcol : (A : Matrix n n K) * (↑U⁻¹ : Matrix n n K) =
      (↑U⁻¹ : Matrix n n K) * diagonal d := by
    ext i j
    rw [mul_diagonal]
    change ((A : Matrix n n K) *ᵥ b j) i = b j i * d j
    rw [he, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hdiag : entryNorm (diagonal d) ≤ Real.exp 1 := by
    apply entryNorm_le
    intro i j
    by_cases h : i = j
    · subst j
      simpa using hd i
    · rw [diagonal_apply_ne _ h, norm_zero]
      exact (Real.exp_pos _).le
  have ha : (A : Matrix n n K) = (↑U⁻¹ : Matrix n n K) * diagonal d * (U : Matrix n n K) := by
    rw [← hcol, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  rw [ha]
  refine (entryNorm_mul_le _ _).trans (mul_le_mul ?_ (le_max_left _ _) (entryNorm_nonneg _) ?_)
  · exact (entryNorm_mul_le _ _).trans (mul_le_mul (le_max_right _ _) hdiag
      (entryNorm_nonneg _) (glNorm_nonneg U))
  · exact mul_nonneg (glNorm_nonneg U) (Real.exp_pos _).le

variable {T : Type v} [Group T]

/-- The differences of the logarithms are bounded above by the height in any
conjugate representation. A unit box in these coordinates has bounded diameter
in the original height. -/
theorem log_coordinates (A : T →* GL n K) (b : Module.Basis n K (n → K))
    (d : T → n → K) (he : ∀ t i, (A t : Matrix n n K) *ᵥ b i = d t i • b i) :
    ∃ (C : ℝ) (l : T → n → ℝ),
      (∀ t s i (B : GL n K), l t i - l s i ≤ Real.log (glNorm (B * A (s⁻¹ * t) * B⁻¹))) ∧
      ∀ t s, (∀ i, |l t i - l s i| ≤ 1) → Real.log (glNorm (A (s⁻¹ * t))) ≤ C := by
  have hn (t : T) (i : n) : d t i ≠ 0 := by
    intro h
    apply image_ne_zero (A t) (b.ne_zero i)
    rw [he, h, zero_smul]
  let l (t : T) (i : n) := Real.log ‖d t i‖
  have hl (t s : T) (i : n) : l t i - l s i = l (s⁻¹ * t) i := by
    have hm : d t i = d (s⁻¹ * t) i * d s i := by
      apply smul_left_injective K (b.ne_zero i)
      dsimp only
      rw [mul_smul, ← he s, ← mulVec_smul, ← he (s⁻¹ * t), mulVec_mulVec, ← Units.val_mul,
        ← map_mul, mul_inv_cancel_left, he]
    unfold l
    rw [hm, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hn _ _))
      (norm_ne_zero_iff.mpr (hn _ _)), add_sub_cancel_right]
  let c := glNorm (basisCoordinateGL b) * Real.exp 1 * glNorm (basisCoordinateGL b)
  refine ⟨Real.log c, l, ?_, ?_⟩
  · intro t s i B
    rw [hl]
    exact Real.log_le_log (norm_pos_iff.mpr (hn _ _))
      (conjugate_eigen_le B _ (b.ne_zero i) (he _ _))
  · have hb (t s : T) (h : ∀ i, l t i - l s i ≤ 1) :
        entryNorm (A (s⁻¹ * t) : Matrix n n K) ≤ c := by
      apply entry_le _ b _ (he _)
      intro i
      exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hn _ _))).mp
        ((hl t s i) ▸ h i : l (s⁻¹ * t) i ≤ 1)
    intro t s h
    apply Real.log_le_log (glNorm_pos _)
    apply max_le (hb t s fun i => (abs_le.mp (h i)).2)
    rw [← map_inv, _root_.mul_inv_rev, inv_inv]
    exact hb s t fun i => by linarith [(abs_le.mp (h i)).1]

end Langlands.Endoscopy.LieKernel.TorusGrowth
