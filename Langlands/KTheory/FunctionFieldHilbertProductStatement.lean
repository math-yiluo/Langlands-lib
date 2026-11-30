import Langlands.KTheory.CurvePlaceHilbertSymbol
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Defs

/-!
# Hilbert reciprocity over a global function field

Let `F` be a function field over a finite field `k` containing a primitive `n`-th root of
unity, with `n` positive. This file states the product formula for the local Hilbert
symbols of `Langlands.KTheory.CurvePlaceHilbertSymbol`: for units `a b : Fˣ`, only
finitely many of the symbols `curvePlaceHilbertSymbol hζ v a b` at the places
`v : AlgebraicCurve.Place k F` differ from `1`, and their product is `1` in
`rootsOfUnity n F`. A function field has no archimedean places, so these are all the
local factors. The file states the theorem and does not prove it.

Moore, *Group extensions of p-adic and adelic linear groups* (1968), §7, printed p. 184
(`moore-1968-group-extensions`), counts function fields in one variable over a finite
field of constants as global fields, and on printed p. 186 states the reciprocity
formula for the full group of roots of unity of the global field as a corollary of the
reciprocity law; raising its factors to a suitable power gives the formula for `n`-th
roots of unity. The local factors use the arithmetic norm residue symbol of Milnor,
*Introduction to Algebraic K-Theory* (1971), Remarks 15.9–15.10
(`milnor-1971-introduction-algebraic-k-theory`).
-/

namespace Langlands.KTheory

universe u

/-- Hilbert reciprocity for the local Hilbert symbols of a global function field. Let `F`
be a function field over a finite field `k`, with compatible algebra structures over `k`
and `RatFunc k`, and let `n` be a positive integer such that `F` contains a primitive
`n`-th root of unity. For all units `a b : Fˣ`, the local symbols
`curvePlaceHilbertSymbol hζ v a b` at the places `v : AlgebraicCurve.Place k F` have
finite multiplicative support, and their finitary product is `1` in
`rootsOfUnity n F`. -/
def FunctionFieldHilbertProductStatement : Prop :=
  ∀ {k F : Type u} [Field k] [Finite k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ),
    Function.HasFiniteMulSupport
        (fun v : AlgebraicCurve.Place k F => curvePlaceHilbertSymbol hζ v a b) ∧
      ∏ᶠ v : AlgebraicCurve.Place k F, curvePlaceHilbertSymbol hζ v a b = 1

end Langlands.KTheory
