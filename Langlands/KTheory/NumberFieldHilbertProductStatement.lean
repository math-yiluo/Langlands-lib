import Langlands.KTheory.NumberFieldHilbertSymbol
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Defs

/-!
# Hilbert reciprocity over a number field

Let `K` be a number field containing a primitive `n`-th root of unity, with `n`
positive. This file states the product formula for the local Hilbert symbols of
`Langlands.KTheory.NumberFieldHilbertSymbol`: for units `a b : Kˣ`, only finitely many
of the finite-place symbols `finiteHilbertSymbol hζ v a b` differ from `1`, and the
product of the archimedean symbols `infiniteHilbertSymbol hζ w a b` over all infinite
places times the product of the finite-place symbols is `1` in `rootsOfUnity n K`.
The file states the theorem and does not prove it.

Moore, *Group extensions of p-adic and adelic linear groups* (1968), §7, printed
p. 186 (`moore-1968-group-extensions`), derives the reciprocity formula from the Artin
reciprocity law for the full group of roots of unity of the global field; raising its
factors to a suitable power gives the formula for `n`-th roots of unity. Milnor,
*Introduction to Algebraic K-Theory* (1971), §16, printed p. 156
(`milnor-1971-introduction-algebraic-k-theory`), states the same formula, and his
Remarks 15.9–15.10 give the norm residue symbol used by the finite-place factors.
-/

namespace Langlands.KTheory

open NumberField IsDedekindDomain

universe u

/-- Hilbert reciprocity for the local Hilbert symbols of a number field. Let `K` be a
number field and `n` a positive integer such that `K` contains a primitive `n`-th
root of unity. For all units `a b : Kˣ`, the finite-place symbols
`finiteHilbertSymbol hζ v a b` at the height-one primes `v` of the ring of integers
have finite multiplicative support, and the product of the infinite-place symbols
`infiniteHilbertSymbol hζ w a b` over all infinite places `w` times the finitary
product of the finite-place symbols is `1` in `rootsOfUnity n K`. -/
def NumberFieldHilbertProductStatement : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (a b : Kˣ),
    Function.HasFiniteMulSupport
        (fun v : HeightOneSpectrum (𝓞 K) => finiteHilbertSymbol hζ v a b) ∧
      (∏ w : InfinitePlace K, infiniteHilbertSymbol hζ w a b) *
        (∏ᶠ v : HeightOneSpectrum (𝓞 K), finiteHilbertSymbol hζ v a b) = 1

end Langlands.KTheory
