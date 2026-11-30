# Hilbert reciprocity over a global function field

The module `Langlands.KTheory.FunctionFieldHilbertProductStatement` states the product
formula for the local Hilbert symbols of a global function field, as the proposition
`Langlands.KTheory.FunctionFieldHilbertProductStatement`. The file states the theorem
and does not prove it.

## Statement

Let `k F : Type u` be fields in one arbitrary universe `u`, with `k` finite. `F` carries
an algebra structure over `k` and over `RatFunc k`, compatible through
`IsScalarTower k (RatFunc k) F`, and `[FunctionField k F]`: `F` is a finite extension of
the rational function field `RatFunc k`. No separability of `F` over `RatFunc k` is
assumed. Let `n` be a positive natural number (`[NeZero n]`), and let
`hζ : (primitiveRoots n F).Nonempty`, so `F` contains a primitive `n`-th root of unity.
For all units `a b : Fˣ`, the proposition asserts two things:

1. Only finitely many places contribute. The function
   `v ↦ curvePlaceHilbertSymbol hζ v a b` on `AlgebraicCurve.Place k F` has finite
   multiplicative support (`Function.HasFiniteMulSupport`).
2. The product formula holds. The finitary product
   `∏ᶠ v : AlgebraicCurve.Place k F, curvePlaceHilbertSymbol hζ v a b` is `1` in
   `rootsOfUnity n F`.

The hypotheses are exactly those under which the local factors are defined in
`Langlands.KTheory.CurvePlaceHilbertSymbol`; the statement adds none.

The local factor `curvePlaceHilbertSymbol hζ v a b` is the one constructed in
`Langlands.KTheory.CurvePlaceHilbertSymbol`. It is the arithmetic Hilbert norm-residue
symbol `hilbertNormResidue` of the images of `a` and `b` in the completion
`curvePlaceCompletion v` of `F` at `v`, carried back to the global group
`rootsOfUnity n F` by the inverse of the isomorphism
`curvePlaceRootsOfUnityEquiv hζ v : rootsOfUnity n F ≃* rootsOfUnity n (curvePlaceCompletion v)`
induced by the completion embedding.

A place `v : AlgebraicCurve.Place k F` is a valuation subring of `F` that contains the
image of `k`, is not all of `F`, and is a principal ideal ring. Every valuation of `F` is
trivial on the finite field `k`, whose nonzero elements are roots of unity, and every
nontrivial valuation of a function field in one variable that is trivial on its
constants is discrete, so these valuation rings are those of all the places of `F`. A function field has no archimedean places, so the product runs over
all local factors.

Mathlib's `finprod` is the product of the factors different from `1` when there are
finitely many of them, and `1` otherwise. The first clause makes the second a statement
about the actual product of all local symbols.

## Sources and derivation

C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publications
Mathématiques de l'IHÉS 35 (1968), §7, printed pp. 184–186 (PDF pp. 28–30). Literature
ID `moore-1968-group-extensions`. On printed p. 184 Moore defines a global field as a
finite algebraic extension of the rationals or a function field in one variable over a
finite field of constants; the completions of a function field are all
non-archimedean local fields. On printed p. 186 he lets `E_v` be the roots of unity in
the completion `k_v`, of order `n(v)`, and `E` the roots of unity in the global field
`k`, of order `N` (Moore writes `n`). The norm residue symbol is
`(a, b)_v = s_v(b)(φ_v(a))`, the Kummer character of `b` evaluated at the local
reciprocity image of `a`. He sets `b_v(x, y) = (x, y)_v ^ (n(v)/N)`, with values in `E`,
and states the reciprocity formula `∏_v b_v(x, y) = 1` for `x, y ∈ k*` as a corollary
of the reciprocity law.

The proposition is the formula for `n`-th roots of unity, where `n` divides `N` because
`F` contains a primitive `n`-th root of unity. Let `(a, b)_{v,n}` be the `n`-th norm
residue symbol at `v`. Since `N` divides `n(v)`, if `γ ^ n(v) = b` then `γ ^ (n(v)/n)` is
an `n`-th root of `b`, and evaluating Kummer characters at `φ_v(a)` gives
`(a, b)_{v,n} = ((a, b)_v) ^ (n(v)/n) = b_v(a, b) ^ (N/n)`. Raising Moore's formula to
the power `N/n` therefore gives `∏_v (a, b)_{v,n} = 1`. The embedding of `F` in each
completion identifies the `n`-th roots of unity of `F` with those of the completion, and
this is how `curvePlaceHilbertSymbol` carries its values back to `rootsOfUnity n F`.

Only finitely many factors differ from `1`. A nonzero element of `F` is a unit at all
but finitely many places. The primitive root makes `n` nonzero in every residue field
(`curvePlaceCompletionResidueField_natCast_ne_zero`), so at a place where `a` and `b`
are both units, adjoining an `n`-th root of `b` gives an unramified extension of the
completion, on which local reciprocity sends the unit `a` to the identity; there the
symbol is `1`.

The local factors use the arithmetic normalization of the norm residue symbol, in which
the first argument acts through local reciprocity on an `n`-th root of the second. This
is the symbol of John Milnor, *Introduction to Algebraic K-Theory*, Annals of
Mathematics Studies 72 (1971), §15, Remarks 15.9–15.10, printed pp. 151–152 (PDF
pp. 153–154), literature ID `milnor-1971-introduction-algebraic-k-theory`, and it is
what `hilbertNormResidue` implements. Moore's §7 does not fix the normalization of the
local reciprocity maps. The opposite normalization inverts every local factor, hence
the whole product, so the product identity is the same.
