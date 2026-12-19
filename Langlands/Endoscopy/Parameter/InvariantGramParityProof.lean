import Langlands.Endoscopy.Parameter.InvariantGramParityStatement

/-! # Proof of the parity of invariant Gram matrices -/

noncomputable section
namespace Langlands.Endoscopy.Parameter

open Matrix LinearMap.BilinForm

universe u

private lemma gram_eq_iff' {N : ℕ} (A C : Matrix (Fin N) (Fin N) ℂ) :
    A = C ↔ ∀ x y, A.toBilin' x y = C.toBilin' x y := by
  constructor
  · rintro rfl x y
    rfl
  · intro h
    exact Matrix.toBilin'.injective (LinearMap.ext fun x => LinearMap.ext (h x))

private lemma gram_invariant_iff' {N : ℕ} (A P Q : Matrix (Fin N) (Fin N) ℂ) :
    Pᵀ * A * Q = A ↔ ∀ x y, A.toBilin' (P *ᵥ x) (Q *ᵥ y) = A.toBilin' x y := by
  rw [gram_eq_iff', ← Matrix.toBilin'_comp]
  rfl

private lemma gram_parity_iff' {N : ℕ} (A R : Matrix (Fin N) (Fin N) ℂ) (ε : ℂ) :
    Aᵀ = ε • (A * R) ↔ ∀ x y, A.toBilin' x y = ε * A.toBilin' y (R *ᵥ x) := by
  rw [gram_eq_iff']
  simp only [toBilin'_apply', dotProduct_transpose_mulVec, smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec]
  exact forall_comm

/-- The pairing `C x y = B y (ρ d x)` is again invariant. By Schur's lemma
(`IsInvariantPairing.proportional`) it is `a • B`. Applying the relation twice and
using the invariance of `B` under `ρ d` gives `a² = 1`. -/
theorem invariantGramParity : InvariantGramParityStatement.{u} := by
  intro Γ _ D N ρ hi A hA
  let B : LinearMap.BilinForm ℂ (Fin N → ℂ) := A.val.toBilin'
  have hB : IsInvariantPairing D ρ B :=
    ⟨nondegenerate_toBilin'_iff_det_ne_zero.mpr A.det_ne_zero,
      fun g => (gram_invariant_iff' A.val _ _).mp (hA g)⟩
  have hd : ∀ x y, B ((ρ D.d).val *ᵥ x) ((ρ D.d).val *ᵥ y) = B x y := by
    intro x y
    have h := hB.2 D.d x y
    rwa [D.fixed] at h
  have hdd : ∀ y, (ρ D.d).val *ᵥ ((ρ D.d⁻¹).val *ᵥ y) = y := by
    intro y
    rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      one_mulVec]
  have hg : ∀ g y, (ρ g).val *ᵥ y =
      (ρ D.d).val *ᵥ ((ρ (D.c (D.c g))).val *ᵥ ((ρ D.d⁻¹).val *ᵥ y)) := by
    intro g y
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
      D.twice]
    congr 3
    group
  let C : LinearMap.BilinForm ℂ (Fin N → ℂ) := B.flip ∘ₗ Matrix.toLin' (ρ D.d).val
  have hCapp : ∀ x y, C x y = B y ((ρ D.d).val *ᵥ x) := by
    intro x y
    simp [C, Matrix.toLin'_apply]
  have hC : ∀ g x y, C ((ρ (D.c g)).val *ᵥ x) ((ρ g).val *ᵥ y) = C x y := by
    intro g x y
    rw [hCapp, hCapp]
    calc B ((ρ g).val *ᵥ y) ((ρ D.d).val *ᵥ ((ρ (D.c g)).val *ᵥ x))
        = B ((ρ D.d).val *ᵥ ((ρ (D.c (D.c g))).val *ᵥ ((ρ D.d⁻¹).val *ᵥ y)))
            ((ρ D.d).val *ᵥ ((ρ (D.c g)).val *ᵥ x)) := by rw [← hg g y]
      _ = B ((ρ (D.c (D.c g))).val *ᵥ ((ρ D.d⁻¹).val *ᵥ y)) ((ρ (D.c g)).val *ᵥ x) := hd _ _
      _ = B ((ρ D.d⁻¹).val *ᵥ y) x := hB.2 (D.c g) _ _
      _ = B ((ρ D.d).val *ᵥ ((ρ D.d⁻¹).val *ᵥ y)) ((ρ D.d).val *ᵥ x) := (hd _ _).symm
      _ = B y ((ρ D.d).val *ᵥ x) := by rw [hdd]
  obtain ⟨a, ha⟩ := hB.proportional hC hi
  have ha' : ∀ x y, B y ((ρ D.d).val *ᵥ x) = a * B x y := fun x y => (hCapp x y).symm.trans (ha x y)
  have hsq : ∀ x y, B x y = a * (a * B x y) := by
    intro x y
    rw [← ha' x y, ← ha' y ((ρ D.d).val *ᵥ x), hd]
  have hn : Nontrivial (Fin N → ℂ) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ Γ) (matrixObject ρ).representation.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : Fin N → ℂ)
  obtain ⟨y, hy⟩ := not_forall.mp (mt (hB.1.1 x) hx)
  have h2 : a * a * B x y = 1 * B x y := by
    rw [one_mul, mul_assoc]
    exact (hsq x y).symm
  have hsign : a = 1 ∨ a = -1 := mul_self_eq_one_iff.mp (mul_right_cancel₀ hy h2)
  have hpar : ∀ x y, B x y = a * B y ((ρ D.d).val *ᵥ x) := by
    intro x y
    rw [ha']
    exact hsq x y
  have hP : HasParity D ρ a := ⟨hsign, B, hB, hpar⟩
  exact ⟨a, hP, (gram_parity_iff' A.val _ a).mpr hpar,
    fun δ hδ => HasParity.unique hi hδ hP⟩

end Langlands.Endoscopy.Parameter
