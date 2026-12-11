import Langlands.Algebra.EnvelopingRightDerivative
import Langlands.Algebra.LieEnvelopingEquiv
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Multiplication for complementary enveloping subalgebras -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

open EnvelopingRightDerivative

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- Multiply the images of two enveloping algebras in the indicated order. -/
def complementaryMultiplication (Q B : LieSubalgebra ℂ L) :
    U Q ⊗[ℂ] U B →ₗ[ℂ] U L :=
  TensorProduct.lift (Algebra.lmul ℂ (U L)).toLinearMap ∘ₗ
    TensorProduct.map (LieEnvelopingEquiv.map Q.incl).toLinearMap
      (LieEnvelopingEquiv.map B.incl).toLinearMap

@[simp]
theorem complementaryMultiplication_tmul (Q B : LieSubalgebra ℂ L) (a : U Q) (b : U B) :
    complementaryMultiplication Q B (a ⊗ₜ[ℂ] b) =
      LieEnvelopingEquiv.map Q.incl a * LieEnvelopingEquiv.map B.incl b := by
  simp [complementaryMultiplication]

variable [FiniteDimensional ℂ L]

private theorem map_basis_monomial (Q : LieSubalgebra ℂ L)
    (e : Fin (Module.finrank ℂ Q) → ℕ) :
    LieEnvelopingEquiv.map Q.incl (orderedPBWBasisOf (Module.finBasis ℂ Q) e) = monoQ Q e := by
  rw [orderedPBWBasisOf_apply, orderedPBWMonomial, monoQ, map_list_prod, List.map_ofFn]
  have h : LieEnvelopingEquiv.map Q.incl ∘
      (fun i => ι (Module.finBasis ℂ Q i) ^ e i) =
      (fun i => ι ((Module.finBasis ℂ Q i : Q) : L) ^ e i) := by
    funext i
    change LieEnvelopingEquiv.map Q.incl (ι (Module.finBasis ℂ Q i) ^ e i) = _
    rw [map_pow, LieEnvelopingEquiv.map_generator]
    rfl
  rw [h]

/-- Ordered multiplication identifies the tensor product of the two enveloping
algebras with the whole enveloping algebra when the Lie subalgebras are complementary. -/
def complementaryMulEquiv {Q B : LieSubalgebra ℂ L}
    (h : IsCompl Q.toSubmodule B.toSubmodule) : U Q ⊗[ℂ] U B ≃ₗ[ℂ] U L :=
  LinearEquiv.ofBijective (complementaryMultiplication Q B) (by
    let cQ := orderedPBWBasisOf (Module.finBasis ℂ Q)
    let cB := orderedPBWBasisOf (Module.finBasis ℂ B)
    let c := cQ.tensorProduct cB
    let e := c.equiv (pbwBasis h) (Fin.appendEquiv _ _)
    have he : complementaryMultiplication Q B = e.toLinearMap := by
      apply c.ext
      rintro ⟨f, g⟩
      symm
      change e (c (f, g)) = _
      rw [show e (c (f, g)) = pbwBasis h (Fin.append f g) from
        Module.Basis.equiv_apply _ _ _ _, pbwBasis_append]
      change monoQ Q f * monoA B.toSubmodule g =
        complementaryMultiplication Q B (cQ.tensorProduct cB (f, g))
      rw [Module.Basis.tensorProduct_apply, complementaryMultiplication_tmul]
      change monoQ Q f * monoQ B g = _
      rw [map_basis_monomial, map_basis_monomial]
    rw [he]
    exact e.bijective)

@[simp]
theorem complementaryMulEquiv_tmul {Q B : LieSubalgebra ℂ L}
    (h : IsCompl Q.toSubmodule B.toSubmodule) (a : U Q) (b : U B) :
    complementaryMulEquiv h (a ⊗ₜ[ℂ] b) =
      LieEnvelopingEquiv.map Q.incl a * LieEnvelopingEquiv.map B.incl b :=
  complementaryMultiplication_tmul Q B a b

@[simp]
theorem complementaryMulEquiv_symm_mul {Q B : LieSubalgebra ℂ L}
    (h : IsCompl Q.toSubmodule B.toSubmodule) (a : U Q) (b : U B) :
    (complementaryMulEquiv h).symm
      (LieEnvelopingEquiv.map Q.incl a * LieEnvelopingEquiv.map B.incl b) = a ⊗ₜ[ℂ] b := by
  rw [← complementaryMulEquiv_tmul h, LinearEquiv.symm_apply_apply]

end Langlands.Algebra.UniversalEnveloping
