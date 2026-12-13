import Langlands.AbelianVariety.FiniteField.HondaTateStatement
import Langlands.RingTheory.PrimeLocalIntegers

/-! # A prime-local twist at the original period -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open PrimeLocalIntegers AbelianVariety

/-- Extract a Weil number for the original period and realize the extra
factor as a left eigenvalue of a prime-local automorphism. -/
def VirtualRootTwistStatement (p r s : ℕ) [Fact p.Prime] (z π t : ℂ) : Prop :=
  0 < s → z ≠ 0 → z ^ s = π * t → IsWeilQNumber (p ^ (r * s)) π →
  (∃ d : ℕ, d.Coprime p ∧ IsIntegral ℤ ((d : ℂ) * t) ∧ IsIntegral ℤ ((d : ℂ) * t⁻¹)) →
  ∃ α β : ℂ, α ^ s = π ∧ β ^ s = t ∧ z = α * β ∧ IsWeilQNumber (p ^ r) α ∧
    ∃ (m : ℕ) (T : (Matrix (Fin m) (Fin m) (PrimeLocalIntegers p))ˣ) (x : Fin m → ℂ),
      x ≠ 0 ∧ ∀ j, (∑ i, x i * (toRat p (T.val i j) : ℂ)) = β * x j

end Langlands.Shimura.PEL.KottwitzPointCount
