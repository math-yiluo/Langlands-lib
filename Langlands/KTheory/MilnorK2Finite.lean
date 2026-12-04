import Langlands.KTheory.MilnorK2Laws
import Langlands.KTheory.MooreSymbol.PowerBound

/-!
# Milnor K₂ of a finite field

Milnor, *Introduction to Algebraic K-Theory* (1971), `milnor-1971-introduction-algebraic-k-theory`
(SHA-256 `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`), Corollary 9.13
(printed p. 78): if `A` is a finite field then `K₂ A = 1`. Here `K₂` is the symbolic group
`MilnorK2 F` of the presentation of Theorem 11.1 (printed p. 93).

`MilnorK2FiniteTrivialStatement` states that every element of `MilnorK2 F` is `1` for every
finite field `F`. `MilnorK2.eq_one_of_finite` proves it for one field: the canonical Steinberg
symbol of a finite field is trivial (`MooreSymbol.symbol_eq_one_of_finite`, the content of
Milnor's Corollary 9.9, printed p. 75), so the identity homomorphism of `MilnorK2 F` and the
trivial homomorphism agree on all symbols, hence are equal by `MilnorK2.hom_ext`.
-/

namespace Langlands.KTheory

universe u

/-- Milnor's Corollary 9.13 for finite fields, for the symbolic group of Theorem 11.1: for every
finite field `F`, every element of `MilnorK2 F` is the identity. -/
def MilnorK2FiniteTrivialStatement : Prop :=
  ∀ (F : Type u) [Field F] [Finite F] (x : MilnorK2 F), x = 1

namespace MilnorK2

/-- Every element of the symbolic degree-two Milnor group of a finite field is `1`. -/
theorem eq_one_of_finite {F : Type*} [Field F] [Finite F] (x : MilnorK2 F) : x = 1 := by
  have h : MonoidHom.id (MilnorK2 F) = 1 := hom_ext fun a b => by
    change symbol F a b = 1
    exact MooreSymbol.symbol_eq_one_of_finite (symbol F) a b
  exact DFunLike.congr_fun h x

end MilnorK2

/-- Proof of `MilnorK2FiniteTrivialStatement` from `MilnorK2.eq_one_of_finite`. -/
theorem milnorK2FiniteTrivialStatement_holds : MilnorK2FiniteTrivialStatement.{u} :=
  fun _ _ _ x => MilnorK2.eq_one_of_finite x

end Langlands.KTheory
