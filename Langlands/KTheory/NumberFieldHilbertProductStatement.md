# Hilbert reciprocity over a number field

The module `Langlands.KTheory.NumberFieldHilbertProductStatement` states the product
formula for the local Hilbert symbols of a number field, as the proposition
`Langlands.KTheory.NumberFieldHilbertProductStatement`. The file states the theorem
and does not prove it.

## Statement

Let `K : Type u` be a number field, in an arbitrary universe `u`. Let `n` be a
positive natural number (`[NeZero n]`), and let `hζ : (primitiveRoots n K).Nonempty`,
so `K` contains a primitive `n`-th root of unity. For all units `a b : Kˣ`, the
proposition asserts two things:

1. Only finitely many finite places contribute. The function
   `v ↦ finiteHilbertSymbol hζ v a b` on `HeightOneSpectrum (𝓞 K)` has finite
   multiplicative support (`Function.HasFiniteMulSupport`).
2. The product formula holds. The product of
   `infiniteHilbertSymbol hζ w a b` over all `w : InfinitePlace K`, times the finitary
   product `∏ᶠ v, finiteHilbertSymbol hζ v a b` over `HeightOneSpectrum (𝓞 K)`, is
   `1` in `rootsOfUnity n K`.

The local factors are the ones constructed in
`Langlands.KTheory.NumberFieldHilbertSymbol`, and all of them take values in the global
group `rootsOfUnity n K`:

- `finiteHilbertSymbol hζ v a b` is the arithmetic Hilbert norm-residue symbol
  `hilbertNormResidue` of the images of `a` and `b` in the completion of `K` at the
  height-one prime `v` of the ring of integers, carried back to `rootsOfUnity n K`.
  The height-one primes of `𝓞 K` are its nonzero prime ideals, so they index the
  finite places of `K`.
- `infiniteHilbertSymbol hζ w a b` is the real-place symbol at a real place and the
  complex-place symbol at a complex place. At a real place its value in `K` is `-1`
  if `n = 2` and both real images of `a` and `b` are negative, and `1` otherwise
  (`coe_infiniteHilbertSymbol_of_isReal`). At a complex place it is `1`
  (`infiniteHilbertSymbol_of_isComplex`).

The product over the infinite places is a `Finset` product over the finite type
`InfinitePlace K`. The product over the finite places is Mathlib's `finprod`, which is
the product of the factors different from `1` when there are finitely many of them, and
`1` otherwise. The first clause makes the second a statement about the actual product
of all local symbols.

## Sources and derivation

C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publications
Mathématiques de l'IHÉS 35 (1968), §7, printed p. 186 (PDF p. 30). Literature ID
`moore-1968-group-extensions`, SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`. Moore lets `E_v`
be the roots of unity in the completion `k_v` and `E` the roots of unity in the global
field `k`, of order `N` (Moore writes `n`). At a finite or real place `v` the group
`E_v` is finite; let `n(v)` be its order. The norm residue symbol is
`(a, b)_v = s_v(b)(φ_v(a))`, the Kummer character of `b` evaluated at the local
reciprocity image of `a`. At a finite or real place he sets
`b_v(x, y) = (x, y)_v ^ (n(v)/N)`, with values in `E`. At a complex place `E_v` is
infinite, Moore uses "obvious conventions" for it, and his Theorem 7.2 records
`b_v = 1` there. He states the reciprocity formula `∏_v b_v(x, y) = 1` for
`x, y ∈ k*` as a corollary of the reciprocity law.

John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72
(1971), §16, printed p. 156 (PDF p. 158), states the same formula
`∏_v (x, y)_v ^ (m(v)/m) = 1` for the number `m` of roots of unity of the number field.
He excludes the complex places, whose group of roots of unity is infinite, and takes
the product over all discrete valuations and all real places. His Reciprocity
Uniqueness Theorem 16.1, printed p. 157 (PDF p. 159), sends a symbol `{x, y}` to the
element of the direct sum `⊕_v μ(F_v)` whose `v`-th component is `(x, y)_v`, so only
finitely many of these symbols differ from `1`. Literature ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.

The proposition is the formula for `n`-th roots of unity, where `n` divides `N`. Let
`(a, b)_{v,n}` be the `n`-th norm residue symbol at `v`.

- At a finite or real place `v`, `N` divides `n(v)`. If `γ ^ n(v) = b`, then
  `γ ^ (n(v)/n)` is an `n`-th root of `b`, and evaluating Kummer characters at
  `φ_v(a)` gives `(a, b)_{v,n} = ((a, b)_v) ^ (n(v)/n) = b_v(a, b) ^ (N/n)`.
- At a complex place `v`, the `n`-th norm residue symbol is `1`, as is Moore's
  `b_v`. The Lean factor `infiniteHilbertSymbol` is `1` there
  (`infiniteHilbertSymbol_of_isComplex`).

Raising Moore's formula to the power `N/n` therefore gives `∏_v (a, b)_{v,n} = 1`
over the finite and real places, and inserting the factors `1` at the complex places
does not change the product. The embedding of `K` in each completion identifies the
`n`-th roots of unity of `K` with those of the completion, and this is how
`finiteHilbertSymbol` and `infiniteHilbertSymbol` carry their values back to
`rootsOfUnity n K`.

The finite-place factors use the arithmetic normalization of the norm residue symbol,
in which the first argument acts through local reciprocity on an `n`-th root of the
second. This is the symbol of Milnor, §15, Remarks 15.9–15.10, printed pp. 151–152
(PDF pp. 153–154), and it is what `hilbertNormResidue` implements. Moore's §7
(printed pp. 185–186) does not fix the normalization of the local reciprocity maps;
the formula holds for any normalization used uniformly at all places, because the
product of the local reciprocity maps is trivial on `k*`.

The real factors do not depend on the normalization. At a real place `n` is `1` or
`2` (`eq_one_or_eq_two_of_isReal`). For `n = 1` the factor is always `1`. For
`n = 2` it is the quadratic sign rule: a negative real number acts on `ℂ` as complex
conjugation, which sends a square root of a negative number to its negative, so the
order-two symbol is `-1` exactly when both arguments are negative. In both cases the
real factor equals its own inverse. The opposite normalization inverts every
finite-place factor and leaves the real factors unchanged, so it inverts the whole
product, and the product identity is the same.
