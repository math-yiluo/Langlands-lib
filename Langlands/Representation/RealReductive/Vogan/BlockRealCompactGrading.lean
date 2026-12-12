import Langlands.Representation.RealReductive.Vogan.BlockRealParabolicCoordinates
import Mathlib.Algebra.Lie.AdjointAction.Basic

/-! # Compact gradings for the real block parabolics -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.GroupScheme.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I]

/-- In the paired basis, a compact generator gives the diagonal with the
specified grade values after multiplication by the imaginary unit. -/
def BlockRealCompactGradingStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) (hσ : Function.Involutive σ) (e : I → ℤ),
    (∀ i, e (σ i) = -e i) →
    let B := blockPairedBasisUnit σ hσ
    ∃ Z : Matrix I I ℝ, Z.transpose = -Z ∧
      (↑(B⁻¹) : Matrix I I ℂ) * (Complex.I • Z.map Complex.ofReal) * (B : Matrix I I ℂ) =
        Matrix.diagonal (fun i => (e i : ℂ))

set_option maxHeartbeats 2600000 in
theorem blockRealCompactGrading : BlockRealCompactGradingStatement := by
  intro I _ _ σ hσ e he B
  let D := Matrix.diagonal (fun i => -(Complex.I * (e i : ℂ)))
  have hDReal : IsRealUnderBlockReversal σ D := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [D, he i]
    · simp [D, hij, σ.injective.ne hij]
  obtain ⟨Z, hZ⟩ := (blockPairedRealCoordinates I σ hσ D).mp hDReal
  have hDCartan : blockReversalCartan σ D = D := by
    ext i j
    change -D (σ j) (σ i) = D i j
    by_cases hij : i = j
    · subst j
      simp [D, he i]
    · simp [D, hij, σ.injective.ne (Ne.symm hij)]
  have hCartan := blockPairedCartan hσ (Z.map Complex.ofReal)
  change blockReversalCartan σ ((↑(B⁻¹) : Matrix I I ℂ) * Z.map Complex.ofReal * (B : Matrix I I ℂ)) =
    (↑(B⁻¹) : Matrix I I ℂ) * (-(Z.map Complex.ofReal).transpose) * (B : Matrix I I ℂ) at hCartan
  rw [hZ, hDCartan, ← hZ] at hCartan
  have hTranspose := (B⁻¹).isUnit.mul_left_cancel (B.isUnit.mul_right_cancel hCartan)
  refine ⟨Z, ?_, ?_⟩
  · ext i j
    have h := congrArg (fun M : Matrix I I ℂ => (M i j).re) hTranspose
    change (Z i j : ℂ).re = (-(Z j i : ℂ)).re at h
    simp only [Complex.neg_re, Complex.ofReal_re] at h
    change Z j i = -Z i j
    linarith
  · rw [Matrix.mul_smul, smul_mul_assoc, hZ]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
    · simp [D, Matrix.smul_apply, hij]

/-- The `z`-eigenspace of the adjoint action of the diagonal grade matrix. -/
noncomputable def blockGradeEigenspace (e : I → ℤ) (z : ℝ) : Submodule ℂ (Matrix I I ℂ) :=
  LinearMap.ker (LieAlgebra.ad ℂ (Matrix I I ℂ) (Matrix.diagonal (fun i => (e i : ℂ))) -
    (z : ℂ) • LinearMap.id)

theorem mem_blockGradeEigenspace_iff (e : I → ℤ) (z : ℝ) (M : Matrix I I ℂ) :
    M ∈ blockGradeEigenspace e z ↔ ∀ i j, (e i : ℝ) - (e j : ℝ) ≠ z → M i j = 0 := by
  let H := Matrix.diagonal (fun i => (e i : ℂ))
  have hEntry : ∀ i j, (⁅H, M⁆ - (z : ℂ) • M) i j =
      ((e i : ℂ) - (e j : ℂ) - (z : ℂ)) * M i j := by
    intro i j
    change ((H * M - M * H) - (z : ℂ) • M) i j = _
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, H, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  change (⁅H, M⁆ - (z : ℂ) • M = 0) ↔ _
  constructor
  · intro h i j hne
    have hZero : ((e i : ℂ) - (e j : ℂ) - (z : ℂ)) * M i j = 0 := by
      rw [← hEntry, h, Matrix.zero_apply]
    apply (mul_eq_zero.mp hZero).resolve_left
    intro heq
    apply hne
    exact_mod_cast sub_eq_zero.mp heq
  · intro h
    ext i j
    rw [hEntry, Matrix.zero_apply]
    by_cases heq : (e i : ℝ) - (e j : ℝ) = z
    · have hEq : (e i : ℂ) - (e j : ℂ) = (z : ℂ) := by exact_mod_cast heq
      rw [hEq, sub_self, zero_mul]
    · rw [h i j heq, mul_zero]

private theorem blockGradeSpan_eq_support (e : I → ℤ) (S : Set ℝ)
    {T : Submodule ℂ (Matrix I I ℂ)}
    (hT : ∀ M : Matrix I I ℂ, M ∈ T ↔ ∀ i j, (e i : ℝ) - (e j : ℝ) ∉ S → M i j = 0) :
    (⨆ z : S, blockGradeEigenspace e z.1) = T := by
  apply le_antisymm
  · apply iSup_le
    intro z M hM
    apply (hT M).mpr
    intro i j hOut
    exact (mem_blockGradeEigenspace_iff e z.1 M).mp hM i j (fun heq => hOut (heq.symm ▸ z.2))
  · intro M hM
    rw [Matrix.matrix_eq_sum_single M]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    let z : ℝ := (e i : ℝ) - (e j : ℝ)
    by_cases h : z ∈ S
    · apply (le_iSup (fun d : S => blockGradeEigenspace e d.1) ⟨z, h⟩)
      apply (mem_blockGradeEigenspace_iff e z _).mpr
      intro k l hkl
      by_cases hik : i = k
      · subst k
        have hjl : j ≠ l := fun heq => hkl (by subst l; rfl)
        simp [hjl]
      · simp [hik]
    · rw [(hT M).mp hM i j h, Matrix.single_zero]
      exact Submodule.zero_mem _

theorem iSup_blockGradeEigenspace_eq_top (e : I → ℤ) :
    (⨆ z : ℝ, blockGradeEigenspace e z) = ⊤ := by
  have hT : ∀ M : Matrix I I ℂ, M ∈ (⊤ : Submodule ℂ (Matrix I I ℂ)) ↔
      ∀ i j, (e i : ℝ) - (e j : ℝ) ∉ (Set.univ : Set ℝ) → M i j = 0 := by simp
  refine le_antisymm le_top ?_
  rw [← blockGradeSpan_eq_support e Set.univ hT]
  exact iSup_le fun z => le_iSup (blockGradeEigenspace e) z.1

theorem mem_zero_blockGradeEigenspace_iff (e : I → ℤ) (M : Matrix I I ℂ) :
    M ∈ blockGradeEigenspace e 0 ↔ blockDiagonalPart ℂ e M = M := by
  rw [mem_blockGradeEigenspace_iff]
  constructor
  · intro h
    ext i j
    rw [blockDiagonalPart_apply]
    split_ifs with heq
    · rfl
    · have hne : (e i : ℝ) - (e j : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr heq
      exact (h i j hne).symm
  · intro heq i j hne
    have h := congrArg (fun M : Matrix I I ℂ => M i j) heq
    rw [blockDiagonalPart_apply] at h
    have hne' : e i ≠ e j := fun h' => hne (by rw [h', sub_self])
    rw [ite_eq_right hne'] at h
    exact h.symm

theorem iSup_nonnegative_blockGradeEigenspace (e : I → ℤ) :
    (⨆ z : Set.Ici (0 : ℝ), blockGradeEigenspace e z.1) =
      (Matrix.blockTriangularSubalgebra ℂ ℂ (OrderDual.toDual ∘ e)).toSubmodule := by
  apply blockGradeSpan_eq_support
  intro M
  change Matrix.BlockTriangular M (OrderDual.toDual ∘ e) ↔ _
  simp only [Matrix.BlockTriangular, Set.mem_Ici, not_le, sub_neg]
  constructor <;> intro h i j hij
  · exact h (show e i < e j by exact_mod_cast hij)
  · exact h i j (by exact_mod_cast (show e i < e j from hij))

/-- The sum of the positive degree spaces consists of the parabolic
matrices with zero block diagonal. -/
theorem mem_iSup_positive_blockGradeEigenspace (e : I → ℤ) (M : Matrix I I ℂ) :
    M ∈ (⨆ z : Set.Ioi (0 : ℝ), blockGradeEigenspace e z.1) ↔
      M.BlockTriangular (OrderDual.toDual ∘ e) ∧ blockDiagonalPart ℂ e M = 0 := by
  let B := Matrix.blockTriangularSubalgebra ℂ ℂ (OrderDual.toDual ∘ e)
  let P : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := blockDiagonalPart ℂ e
      map_add' := fun X Y => by
        ext i j
        simp only [blockDiagonalPart_apply, Matrix.add_apply]
        split <;> simp
      map_smul' := fun c X => by
        ext i j
        simp only [blockDiagonalPart_apply, Matrix.smul_apply, RingHom.id_apply]
        split <;> simp }
  have hT (X : Matrix I I ℂ) : X ∈ B.toSubmodule ⊓ LinearMap.ker P ↔
      ∀ i j, (e i : ℝ) - (e j : ℝ) ∉ Set.Ioi (0 : ℝ) → X i j = 0 := by
    change (X.BlockTriangular (OrderDual.toDual ∘ e) ∧ blockDiagonalPart ℂ e X = 0) ↔ _
    constructor
    · rintro ⟨hUpper, hDiag⟩ i j hij
      have hle : e i ≤ e j := by
        have hle' : (e i : ℝ) ≤ (e j : ℝ) := sub_nonpos.mp (le_of_not_gt hij)
        exact_mod_cast hle'
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hUpper hlt
      · have h := congrArg (fun X : Matrix I I ℂ => X i j) hDiag
        simpa [blockDiagonalPart_apply, heq] using h
    · intro h
      refine ⟨fun i j hij => h i j ?_, ?_⟩
      · change e i < e j at hij
        have hlt : (e i : ℝ) < (e j : ℝ) := by exact_mod_cast hij
        exact not_lt_of_ge (sub_nonpos.mpr hlt.le)
      · ext i j
        rw [blockDiagonalPart_apply, Matrix.zero_apply]
        split_ifs with heq
        · exact h i j (by simp [heq])
        · rfl
  rw [blockGradeSpan_eq_support e (Set.Ioi 0) hT]
  rfl

end Langlands.RealReductive
