import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.Trace.Basic

/-! # Positive trace weights for averaging a CM action -/

noncomputable section

open NumberField Module
open scoped ComplexConjugate

namespace Langlands

variable (M : Type*) [Field M] [NumberField M] [IsCMField M]

local notation "σ" => IsCMField.complexConj M
local notation "ι" => Fin (finrank ℚ M)

/-- The rational trace form with complex conjugation on the second variable. -/
def cmTraceForm : LinearMap.BilinForm ℚ M :=
  (Algebra.traceForm ℚ M).compl₂ ((σ).restrictScalars ℚ).toLinearMap

theorem cmTraceForm_apply (x y : M) :
    cmTraceForm M x y = Algebra.trace ℚ M (x * σ y) := rfl

theorem cmTraceForm_pos {x : M} (hx : x ≠ 0) : 0 < cmTraceForm M x x := by
  let : Nonempty (M →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  have he := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x * σ x)
  have hr : 0 < (algebraMap ℚ ℂ (Algebra.trace ℚ M (x * σ x))).re := by
    rw [he, Complex.re_sum]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro τ _
    have hτ : τ (σ x) = conj (τ x) := IsCMField.complexEmbedding_complexConj M τ.toRingHom x
    rw [map_mul, hτ, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr ((map_ne_zero τ).mpr hx)
  rw [cmTraceForm_apply]
  simpa using hr

theorem cmTraceForm_symm : (cmTraceForm M).IsSymm := by
  constructor
  intro x y
  rw [cmTraceForm_apply, cmTraceForm_apply, ← Algebra.trace_eq_of_algEquiv
    ((σ).restrictScalars ℚ) (x * σ y)]
  change Algebra.trace ℚ M (σ (x * σ y)) = _
  rw [map_mul, IsCMField.complexConj_apply_apply, mul_comm]

/-- A rational basis orthogonal for the positive trace form. -/
structure CMTraceBasis where
  basis : Basis ι ℚ M
  orthogonal : (cmTraceForm M).IsOrthoᵢ basis

namespace CMTraceBasis

theorem nonempty : Nonempty (CMTraceBasis M) := by
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (cmTraceForm_symm M))
  exact ⟨b, hb⟩

variable {M} (B : CMTraceBasis M)

/-- Reciprocals of the diagonal entries of the trace form. -/
def weight (i : ι) : ℚ := (cmTraceForm M (B.basis i) (B.basis i))⁻¹

theorem weight_pos (i : ι) : 0 < B.weight i :=
  inv_pos.mpr (cmTraceForm_pos M (B.basis.ne_zero i))

theorem coord (x : M) (i : ι) :
    B.basis.repr x i = B.weight i * cmTraceForm M x (B.basis i) := by
  have he : cmTraceForm M x (B.basis i) =
      B.basis.repr x i * cmTraceForm M (B.basis i) (B.basis i) := by
    conv => lhs; arg 1; rw [← B.basis.sum_repr x]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    · intro j _ hj
      have hz : cmTraceForm M (B.basis j) (B.basis i) = 0 := B.orthogonal hj
      rw [map_smul, LinearMap.smul_apply, hz, smul_zero]
    · simp
  rw [he, mul_comm (B.basis.repr x i), ← mul_assoc, weight,
    inv_mul_cancel₀ (cmTraceForm_pos M (B.basis.ne_zero i)).ne', one_mul]

private theorem balance (a : M) (i j : ι) :
    B.weight i * B.basis.repr (a * B.basis i) j =
    B.weight j * B.basis.repr (σ a * B.basis j) i := by
  rw [B.coord, B.coord, mul_left_comm, (cmTraceForm_symm M).eq _ (B.basis i),
    cmTraceForm_apply, cmTraceForm_apply, map_mul (σ), IsCMField.complexConj_apply_apply]
  congr 3
  ring

/-- In a bilinear expression averaged over this basis, an action on the
first input can be moved to the second input by complex conjugation. -/
theorem average {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : M →ₗ[ℚ] M →ₗ[ℚ] V) (a : M) :
    ∑ i, B.weight i • f (a * B.basis i) (B.basis i) =
    ∑ i, B.weight i • f (B.basis i) (σ a * B.basis i) := by
  calc
    _ = ∑ i, ∑ j, (B.weight i * B.basis.repr (a * B.basis i) j) • f (B.basis j) (B.basis i) := by
      apply Finset.sum_congr rfl
      intro i _
      conv => lhs; arg 2; arg 1; rw [← B.basis.sum_repr (a * B.basis i)]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        Finset.smul_sum, smul_smul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      conv => rhs; arg 2; arg 2; rw [← B.basis.sum_repr (σ a * B.basis j)]
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [B.balance]

end CMTraceBasis
end Langlands
