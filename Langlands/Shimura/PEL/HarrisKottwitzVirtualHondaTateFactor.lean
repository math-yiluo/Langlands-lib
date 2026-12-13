import Langlands.AbelianScheme.PrimeToP
import Langlands.AbelianVariety.FiniteField.FrobeniusAlgebra

/-! # Isolating a rational conjugacy class in a finite-field twist -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry Langlands.AbelianScheme Polynomial

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- Isolate a chosen root of the minimal polynomial of twisted Frobenius
by passing to an abelian scheme with a prime-local unit over the same field. -/
def VirtualFiniteFactorStatement (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k]
    (A : AbelianScheme (Spec (.of k))) (u : (EndP p A)ˣ) (z : ℂ) : Prop :=
  IsIntegral ℚ z →
  aeval z (minpoly ℚ (endPToEnd0 p A u * endToEnd0 A (fieldFrobenius A))) = 0 →
  ∃ (B : AbelianScheme (Spec (.of k))) (w : (EndP p B)ˣ), Nontrivial (End0 B) ∧
    minpoly ℚ (endPToEnd0 p B w * endToEnd0 B (fieldFrobenius B)) = minpoly ℚ z

end Langlands.Shimura.PEL.KottwitzPointCount
