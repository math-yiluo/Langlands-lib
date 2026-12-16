import Langlands.Endoscopy.Classical.SplitBCStatement
import Langlands.Endoscopy.Parameter.ParityMatrix
import Langlands.GroupScheme.SymplecticMatrix.Darboux
import Langlands.LinearAlgebra.GramQuadraticComparison
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed

/-! # Dual parameter tests for split odd special orthogonal and symplectic groups -/

namespace Langlands.Endoscopy.SplitBC

open _root_.Matrix Parameter GroupScheme.SymplecticMatrix
open LinearAlgebra.OrthogonalCocycleDescent

universe u

private lemma gram_isUnit (b : Family) (n : ℕ) : IsUnit (gram b n ℂ) := by
  apply IsUnit.of_mul_eq_one (gram b n ℂ)ᵀ
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp only [transpose_apply, gram, of_apply, ite_true, Fin.rev_inj, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      split <;> simp
    · simp [h]
  · intro k _ hk
    simp [gram, hk]
  · simp

private lemma gram_sp_skew (n : ℕ) : (gram .sp n ℂ)ᵀ = -gram .sp n ℂ := by
  ext i j
  by_cases h : j = i.rev
  · subst j
    have hi : n ≤ i.rev.val ↔ ¬ n ≤ i.val := by
      have hlt : i.val < 2 * n := i.isLt
      change n ≤ 2 * n - (i.val + 1) ↔ ¬ n ≤ i.val
      omega
    simp only [transpose_apply, gram, of_apply, Fin.rev_rev, ite_true, Matrix.neg_apply, true_and, hi]
    split <;> simp_all
  · have h' : i ≠ j.rev := fun he => h (Fin.rev_eq_iff.mpr he).symm
    simp [gram, h, h']

private lemma gram_oddSO_symm (n : ℕ) : (gram .oddSO n ℂ)ᵀ = gram .oddSO n ℂ := by
  ext i j
  have h : i = j.rev ↔ j = i.rev := Fin.rev_eq_iff.symm.trans eq_comm
  simp [gram, h]

variable {N n : ℕ}

/-- Use the same block size for every nonsingular skew form in dimension `2 * n`. -/
private lemma darboux (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (ha : Aᵀ = -A) (hu : IsUnit A) :
    ∃ (P : Matrix (Fin n ⊕ Fin n) (Fin (2 * n)) ℂ)
      (R : Matrix (Fin (2 * n)) (Fin n ⊕ Fin n) ℂ),
      P * R = 1 ∧ R * P = 1 ∧ P * A * Pᵀ = J (Fin n) ℂ := by
  have hd (i) : A i i = 0 :=
    CharZero.eq_neg_self_iff.mp (congrArg (fun X => X i i) ha)
  obtain ⟨k, P, R, hPR, hRP, hP⟩ := exists_mul_mul_transpose_eq_J A ha hd
    ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero
  have hk : k = n := by
    have hp := (Matrix.rank_mul_le_left P R).trans P.rank_le_card_width
    have hr := (Matrix.rank_mul_le_left R P).trans R.rank_le_card_width
    simp only [hPR, hRP, Matrix.rank_one, Fintype.card_sum, Fintype.card_fin] at hp hr
    omega
  subst k
  exact ⟨P, R, hPR, hRP, hP⟩

private lemma skew_congruent {B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hb : Bᵀ = -B) (hu : IsUnit B) (A : GeneralLinear (2 * n) ℂ) (ha : A.valᵀ = -A.val) :
    GramCongruent A.val B := by
  obtain ⟨P, R, _, hRP, hP⟩ := darboux A.val ha A.isUnit
  obtain ⟨S, T, hST, _, hS⟩ := darboux B hb hu
  have hU : R * S * (T * P) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hST, Matrix.one_mul, hRP]
  refine ⟨(IsUnit.of_mul_eq_one _ hU).unit, ?_⟩
  change R * S * B * (R * S)ᵀ = A.val
  calc
    _ = R * (S * B * Sᵀ) * Rᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = R * P * A.val * (R * P)ᵀ := by rw [hS, ← hP]; simp only [transpose_mul, Matrix.mul_assoc]
    _ = A.val := by rw [hRP, transpose_one, Matrix.one_mul, Matrix.mul_one]

private lemma det_of_sp_isometry {B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    (hb : Bᵀ = -B) (hu : IsUnit B) (g : GeneralLinear (2 * n) ℂ)
    (hg : g.valᵀ * B * g.val = B) : g.val.det = 1 := by
  obtain ⟨P, R, hPR, hRP, hP⟩ := darboux B hb hu
  have h := SymplecticGroup.det_eq_one
    ((mul_mul_mem_symplecticGroup_iff hRP hP g.valᵀ).mpr (by rwa [transpose_transpose]))
  -- Compare determinants across the two index types using det(1 + XY) = det(1 + YX).
  have he := det_mul_add_one_comm P ((g.valᵀ - 1) * R)
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPR, sub_add_cancel,
    Matrix.mul_assoc (g.valᵀ - 1), hRP, Matrix.mul_one, sub_add_cancel, det_transpose] at he
  exact he.symm.trans h

private lemma symm_congruent (A : GeneralLinear (2 * n + 1) ℂ) (ha : A.valᵀ = A.val) :
    GramCongruent A.val (gram .oddSO n ℂ) := by
  let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have sep {B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ} (hb : Bᵀ = B) (hu : IsUnit B) :
      (QuadraticMap.associated B.toQuadraticForm').SeparatingLeft := by
    change (QuadraticMap.associatedHom ℂ (LinearMap.BilinMap.toQuadraticMap
      (Matrix.toLinearMap₂' ℂ (S₁ := ℂ) (S₂ := ℂ) B))).SeparatingLeft
    rw [QuadraticMap.associated_left_inverse ℂ (bilinear_symm_of_matrix_symm hb)]
    exact (LinearMap.nondegenerate_toLinearMap₂'_iff_det_ne_zero.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero).1
  exact gramCongruent_of_equivalent ha (gram_oddSO_symm n)
    (QuadraticForm.equivalent_of_isAlgClosed _ _ (sep ha A.isUnit)
      (sep (gram_oddSO_symm n) (gram_isUnit .oddSO n)))

private lemma mem_points (b : Family) (n : ℕ) (g : GeneralLinear (size b n) ℂ) :
    g ∈ points b n ℂ ↔
      g.valᵀ * gram b n ℂ * g.val = gram b n ℂ ∧ GeneralLinearGroup.det g = 1 := by
  rw [points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff,
    show g.val.map (AlgHom.id ℂ ℂ) = g.val from rfl]
  cases b with
  | oddSO => rfl
  | sp =>
    refine ⟨fun h => ⟨h.1, Units.ext ?_⟩, fun h => ⟨h.1, Subgroup.mem_top _⟩⟩
    exact det_of_sp_isometry (n := n) (gram_sp_skew n) (gram_isUnit .sp n) g h.1

/-- Pull the isometry equation for the conjugate back along `C`. -/
private lemma conj_isometry (Q : Matrix (Fin N) (Fin N) ℂ) (C g : GeneralLinear N ℂ) :
    (C * g * C⁻¹).valᵀ * Q * (C * g * C⁻¹).val = Q ↔
      g.valᵀ * (C.valᵀ * Q * C.val) * g.val = C.valᵀ * Q * C.val := by
  have hinj : Function.Injective (fun X => C.valᵀ * X * C.val) :=
    fun _ _ h => ((Matrix.isUnit_transpose _).mpr C.isUnit).mul_left_cancel
      (C.isUnit.mul_right_cancel h)
  have he : (C * g * C⁻¹).val * C.val = C.val * g.val := by
    rw [← Units.val_mul, inv_mul_cancel_right, Units.val_mul]
  rw [← hinj.eq_iff]
  change C.valᵀ * ((C * g * C⁻¹).valᵀ * Q * (C * g * C⁻¹).val) * C.val = _ ↔ _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    Matrix.mul_assoc _ (C * g * C⁻¹).val, he, transpose_mul]
  simp only [Matrix.mul_assoc]

variable {Γ : Type u} [Group Γ]

private lemma parameter_iff (b : Family) (n : ℕ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hs : (gram b n ℂ)ᵀ = ε • gram b n ℂ)
    (hc : ∀ A : GeneralLinear (size b n) ℂ, A.valᵀ = ε • A.val →
      GramCongruent A.val (gram b n ℂ)) (ρ : Γ →* GeneralLinear (size b n) ℂ) :
    HasParity (.untwisted Γ) ρ ε ∧ GeneralLinearGroup.det.comp ρ = 1 ↔
      ∃ C : GeneralLinear (size b n) ℂ, ∀ γ, C * ρ γ * C⁻¹ ∈ points b n ℂ := by
  have test (C : GeneralLinear (size b n) ℂ) (γ : Γ) :
      C * ρ γ * C⁻¹ ∈ points b n ℂ ↔
        (ρ γ).valᵀ * (C.valᵀ * gram b n ℂ * C.val) * (ρ γ).val = C.valᵀ * gram b n ℂ * C.val ∧
        GeneralLinearGroup.det (ρ γ) = 1 := by
    rw [mem_points, conj_isometry, map_mul, map_mul, map_inv,
      mul_comm (GeneralLinearGroup.det C), mul_inv_cancel_right]
  rw [parityMatrix Γ (.untwisted Γ) _ ρ ε]
  simp only [HasMatrixParity, ConjugationData.untwisted, MulAut.one_apply, map_one,
    Units.val_one, Matrix.mul_one]
  constructor
  · rintro ⟨⟨_, A, hinv, hsign⟩, hd⟩
    obtain ⟨P, hP⟩ := hc A hsign
    -- GramCongruent uses rows, so transpose its witness to act on columns.
    let C : GeneralLinear (size b n) ℂ := ((Matrix.isUnit_transpose _).mpr P.isUnit).unit
    have hC : C.valᵀ * gram b n ℂ * C.val = A.val := by
      change P.valᵀᵀ * gram b n ℂ * P.valᵀ = A.val
      rw [transpose_transpose]
      exact hP
    refine ⟨C, fun γ => (test C γ).mpr ?_⟩
    rw [hC]
    exact ⟨hinv γ, DFunLike.congr_fun hd γ⟩
  · rintro ⟨C, hC⟩
    have h (γ : Γ) := (test C γ).mp (hC γ)
    have hu := (((Matrix.isUnit_transpose _).mpr C.isUnit).mul (gram_isUnit b n)).mul C.isUnit
    refine ⟨⟨hε, hu.unit, fun γ => (h γ).1, ?_⟩, MonoidHom.ext fun γ => (h γ).2⟩
    rw [hu.unit_spec, transpose_mul, transpose_mul, transpose_transpose, hs,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma oddSO_iff (ρ : Γ →* GeneralLinear (2 * n) ℂ) :
    ForOddSO n ρ ↔ ∃ C : GeneralLinear (2 * n) ℂ, ∀ γ, C * ρ γ * C⁻¹ ∈ dual .oddSO n := by
  apply parameter_iff .sp n (-1) (Or.inr rfl) _ _ ρ
  · rw [neg_one_smul, gram_sp_skew]
  · intro A ha
    rw [neg_one_smul] at ha
    exact skew_congruent (n := n) (gram_sp_skew n) (gram_isUnit .sp n) A ha

private lemma sp_iff (ρ : Γ →* GeneralLinear (2 * n + 1) ℂ) :
    ForSp n ρ ↔ ∃ C : GeneralLinear (2 * n + 1) ℂ, ∀ γ, C * ρ γ * C⁻¹ ∈ dual .sp n := by
  apply parameter_iff .oddSO n 1 (Or.inl rfl) _ _ ρ
  · rw [one_smul, gram_oddSO_symm]
  · intro A ha
    rw [one_smul] at ha
    exact symm_congruent (n := n) A ha

/-- The standard inclusions have the required parity and determinant. These conditions are
equivalent to putting the entire image of a representation in the dual group in one basis. -/
theorem dualStatement : DualStatement.{u} := by
  intro n
  refine ⟨(oddSO_iff (n := n) _).mpr ?_, (sp_iff (n := n) _).mpr ?_,
    fun Γ _ => ⟨fun ρ => oddSO_iff ρ, fun ρ => sp_iff ρ⟩⟩
  all_goals
    refine ⟨1, fun g => ?_⟩
    rw [one_mul, inv_one, mul_one]
    exact g.property

end Langlands.Endoscopy.SplitBC
