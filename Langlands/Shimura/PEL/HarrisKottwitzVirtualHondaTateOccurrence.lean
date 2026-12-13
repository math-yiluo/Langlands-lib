import Langlands.AbelianVariety.FiniteField.HondaTateExistenceStatement
import Langlands.AbelianScheme.PrimeToP
import Langlands.AbelianVariety.FiniteField.FrobeniusAlgebra

/-! # Occurrence in a finite-field twist at the given period -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry Langlands.AbelianScheme Polynomial

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A complex number whose power differs from a Weil number by a unit at
`p` occurs in a prime-local twist of genuine Frobenius, conditional on
ordinary Honda–Tate existence. -/
def VirtualFiniteOccurrenceStatement (p r s : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Finite k] (z π t : ℂ) : Prop :=
  AbelianVariety.HondaTateExistenceStatement → Nat.card k = p ^ r →
  0 < s → z ≠ 0 → z ^ s = π * t → AbelianVariety.IsWeilQNumber (p ^ (r * s)) π →
  (∃ d : ℕ, d.Coprime p ∧ IsIntegral ℤ ((d : ℂ) * t) ∧ IsIntegral ℤ ((d : ℂ) * t⁻¹)) →
  ∃ (P : AbelianScheme (Spec (CommRingCat.of k))) (u : (EndP p P)ˣ),
    ∀ f : ℚ[X], aeval (endPToEnd0 p P u * endToEnd0 P (fieldFrobenius P)) f = 0 →
      aeval z f = 0

end Langlands.Shimura.PEL.KottwitzPointCount
