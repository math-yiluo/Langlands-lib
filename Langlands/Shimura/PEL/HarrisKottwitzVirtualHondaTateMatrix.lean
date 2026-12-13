import Langlands.AbelianScheme.PrimeToP
import Langlands.AbelianVariety.FiniteField.FrobeniusAlgebra

/-! # A matrix twist of finite-field Frobenius -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry Langlands.AbelianScheme Langlands.PrimeLocalIntegers

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- An invertible prime-local matrix yields a prime-local automorphism of
a power, with the expected rational coordinates after composing with Frobenius. -/
def VirtualMatrixTwistStatement (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Finite k]
    (A : AbelianScheme (Spec (CommRingCat.of k))) (m : ℕ)
    (T : (Matrix (Fin m) (Fin m) (PrimeLocalIntegers p))ˣ) : Prop :=
  ∃ (P : AbelianScheme (Spec (CommRingCat.of k))) (u : (EndP p P)ˣ)
    (e : End0 P ≃ₐ[ℚ] Matrix (Fin m) (Fin m) (End0 A)),
    e (endPToEnd0 p P u * endToEnd0 P (fieldFrobenius P)) =
      Matrix.of fun i j => toRat p (T.val i j) • endToEnd0 A (fieldFrobenius A)

end Langlands.Shimura.PEL.KottwitzPointCount
