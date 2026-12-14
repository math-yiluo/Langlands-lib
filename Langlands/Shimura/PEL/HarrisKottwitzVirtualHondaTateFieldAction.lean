import Mathlib.NumberTheory.NumberField.Basic
import Langlands.AbelianScheme.PrimeToP
import Langlands.AbelianVariety.FiniteField.FrobeniusAlgebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Extending a twisted Frobenius action to a number field -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry Langlands.AbelianScheme IntermediateField

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- The extension from the rational field of twisted Frobenius to `M`
can be made on a finite power over the same finite field. -/
def VirtualFiniteFieldActionStatement (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k]
    (A : AbelianScheme (Spec (.of k))) (u : (EndP p A)ˣ) {M : Type} [Field M] [NumberField M]
    (g : M) : Prop :=
  let x := endPToEnd0 p A u * endToEnd0 A (fieldFrobenius A)
  let I := Fin (Module.finrank ℚ⟮g⟯ M)
  Nontrivial (End0 A) → minpoly ℚ x = minpoly ℚ g →
  ∃ (B : AbelianScheme (Spec (.of k))) (w : (EndP p B)ˣ)
    (e : End0 B ≃ₐ[ℚ] Matrix I I (End0 A)) (ρ : M →ₐ[ℚ] End0 B),
    Function.Injective ρ ∧ ρ g = endPToEnd0 p B w * endToEnd0 B (fieldFrobenius B) ∧
    e (ρ g) = Matrix.scalar I x

end Langlands.Shimura.PEL.KottwitzPointCount
