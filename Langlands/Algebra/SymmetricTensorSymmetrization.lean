import Langlands.Algebra.SymmetricAlgebraEnvelopingSymmetrization

/-! # Symmetric tensors embed in the symmetric algebra -/

noncomputable section

universe v

set_option autoImplicit false

namespace Langlands.Algebra.SymmetricTensorSymmetrization

open Langlands.Algebra.UniversalEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type) [Field R] (M : Type v) [AddCommGroup M] [Module R M]

local notation "T" => TensorAlgebra R M

/-- Normalized symmetrization `Sym(M) → Tens(M)`, `x₁ ⋯ x_d ↦ (d!)⁻¹ ∑_π x_{π 1} ⊗ ⋯ ⊗ x_{π d}`.
It is the Library's symmetrization into the enveloping algebra of the Lie algebra `Tens(M)`
(with the commutator bracket), followed by the identity of `Tens(M)` extended to its enveloping
algebra. -/
def tensorSymmetrization : SymmetricAlgebra R M →ₗ[R] T :=
  (UniversalEnvelopingAlgebra.lift R (LieHom.id : T →ₗ⁅R⁆ T)).toLinearMap ∘ₗ
    symmetricAlgebraSymmetrize R T ∘ₗ
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R T) ∘ₗ TensorAlgebra.ι R)).toLinearMap

variable {R M}

/-- The symmetrized word with all letters equal is that ordered word. -/
theorem symmetricWord_replicate [CharZero R] {L : Type v} [LieRing L] [LieAlgebra R L]
    (d : ℕ) (y : L) :
    symmetricWord R L (List.replicate d y).length (List.replicate d y).get =
      UniversalEnvelopingAlgebra.ι R y ^ d := by
  have hconst : ∀ e : Equiv.Perm (Fin (List.replicate d y).length),
      (List.replicate d y).get ∘ e = (List.replicate d y).get := by
    intro e
    funext i
    simp
  rw [symmetricWord_apply]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul, orderedWord_apply,
    List.ofFn_get]
  simp [word, List.map_replicate, List.prod_replicate]

theorem tensorSymmetrization_ι_pow [CharZero R] (x : M) (d : ℕ) :
    tensorSymmetrization R M (SymmetricAlgebra.ι R M x ^ d) = TensorAlgebra.ι R x ^ d := by
  simp only [tensorSymmetrization, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow,
    SymmetricAlgebra.lift_ι_apply]
  have hprod : (SymmetricAlgebra.ι R T) (TensorAlgebra.ι R x) ^ d =
      ((List.replicate d (TensorAlgebra.ι R x)).map (SymmetricAlgebra.ι R T)).prod := by
    rw [List.map_replicate, List.prod_replicate]
  rw [hprod, symmetricAlgebraSymmetrize_prod, symmetricWord_replicate, map_pow,
    UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- On the span of the tensor powers `x ⊗ ⋯ ⊗ x`, symmetrization inverts the projection to the
symmetric algebra. -/
theorem tensorSymmetrization_algHom_of_mem [CharZero R] {s : T}
    (hs : s ∈ Submodule.span R (Set.range fun p : M × ℕ => TensorAlgebra.ι R p.1 ^ p.2)) :
    tensorSymmetrization R M (SymmetricAlgebra.algHom R M s) = s := by
  induction hs using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨x, d⟩, rfl⟩ := hu
    have h : SymmetricAlgebra.algHom R M (TensorAlgebra.ι R x ^ d) =
        SymmetricAlgebra.ι R M x ^ d := by
      rw [map_pow]
      rfl
    rw [h, tensorSymmetrization_ι_pow]
  | zero => simp
  | add u w _ _ hu hw => rw [map_add, map_add, hu, hw]
  | smul c u _ hu => rw [map_smul, map_smul, hu]

/-- The projection `Tens(M) → Sym(M)` is injective on the span of the tensor powers. -/
theorem algHom_injOn [CharZero R] :
    Set.InjOn (SymmetricAlgebra.algHom R M)
      (Submodule.span R (Set.range fun p : M × ℕ => TensorAlgebra.ι R p.1 ^ p.2) : Set T) := by
  intro s hs s' hs' h
  rw [← tensorSymmetrization_algHom_of_mem hs, ← tensorSymmetrization_algHom_of_mem hs', h]

end Langlands.Algebra.SymmetricTensorSymmetrization
