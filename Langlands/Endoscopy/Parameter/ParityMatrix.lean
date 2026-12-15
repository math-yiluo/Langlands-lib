import Langlands.Endoscopy.Parameter.ParityComparisonStatement

/-!
# The matrix criterion for parity

Mok §2.2, equations (2.2.4)–(2.2.6).
-/

namespace Langlands.Endoscopy.Parameter

open Matrix LinearMap.BilinForm

variable {N : ℕ}

private lemma gram_eq_iff (A C : Matrix (Fin N) (Fin N) ℂ) :
    A = C ↔ ∀ x y, A.toBilin' x y = C.toBilin' x y := by
  constructor
  · rintro rfl x y
    rfl
  · intro h
    exact Matrix.toBilin'.injective (LinearMap.ext fun x => LinearMap.ext (h x))

private lemma gram_invariant_iff (A P Q : Matrix (Fin N) (Fin N) ℂ) :
    Pᵀ * A * Q = A ↔ ∀ x y, A.toBilin' (P *ᵥ x) (Q *ᵥ y) = A.toBilin' x y := by
  rw [gram_eq_iff, ← Matrix.toBilin'_comp]
  rfl

private lemma gram_parity_iff (A R : Matrix (Fin N) (Fin N) ℂ) (ε : ℂ) :
    Aᵀ = ε • (A * R) ↔ ∀ x y, A.toBilin' x y = ε * A.toBilin' y (R *ᵥ x) := by
  rw [gram_eq_iff]
  simp only [toBilin'_apply', dotProduct_transpose_mulVec, smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec]
  exact forall_comm

/-- The Gram matrix identifies the bilinear and matrix conditions at each sign. -/
theorem parityMatrix : ParityMatrixStatement := by
  intro Γ _ D N ρ ε
  constructor
  · rintro ⟨hε, B, ⟨hnd, hinv⟩, hpar⟩
    obtain ⟨A, rfl⟩ := Matrix.toBilin'.surjective B
    have hdet := nondegenerate_toBilin'_iff_det_ne_zero.mp hnd
    exact ⟨hε, GeneralLinearGroup.mkOfDetNeZero A hdet,
      fun g => (gram_invariant_iff A _ _).mpr (hinv g), (gram_parity_iff A _ ε).mpr hpar⟩
  · rintro ⟨hε, A, hinv, hpar⟩
    exact ⟨hε, A.val.toBilin',
      ⟨nondegenerate_toBilin'_iff_det_ne_zero.mpr A.det_ne_zero,
        fun g => (gram_invariant_iff A.val _ _).mp (hinv g)⟩,
      (gram_parity_iff A.val _ ε).mp hpar⟩

end Langlands.Endoscopy.Parameter
