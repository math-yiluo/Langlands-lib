import Langlands.KTheory.HilbertNormResidue
import Langlands.KTheory.HilbertTameResidue
import Langlands.KTheory.TameSymbol

/-!
# Tame formula for the arithmetic Hilbert symbol

`HilbertNormResidueTameStatement` states that, for a nonarchimedean local field `F`
containing a primitive `n`-th root of unity with `n` invertible in the residue field
`𝓀[F]`, the arithmetic Hilbert norm-residue symbol `hilbertNormResidue hζ a b` of two
units is `tameResiduePower` applied to the inverse of the tame symbol of `a` and `b` for
the normalized discrete valuation, transported to `𝓀[F]` by `discreteResidueEquiv`.
Its reduction is therefore `((-1)^(v(a)v(b)) a^(v(b)) b^(-v(a)))^(-(q-1)/n)`, where `q` is
the order of `𝓀[F]`. The tame symbol follows Milnor, *Introduction to Algebraic
K-Theory* (1971), Lemma 11.5, and the Hilbert symbol his Remarks 15.9–15.10 with the
arithmetic Artin map. This file states the formula and does not prove it.
-/

namespace Langlands.KTheory

open Langlands.ClassFieldTheory.Local ValuativeRel

universe u

/-- For tame degree, the arithmetic Hilbert symbol of two units is the residue
power homomorphism applied to the inverse of their tame symbol, transported to
the residue field `𝓀[F]`. -/
def HilbertNormResidueTameStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hn : (n : 𝓀[F]) ≠ 0) (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ),
    hilbertNormResidue hζ a b =
      tameResiduePower hn hζ
        ((Units.map (discreteResidueEquiv F).toMonoidHom
          (tameSymbol (discreteLocalValuation F) a b))⁻¹)

end Langlands.KTheory
