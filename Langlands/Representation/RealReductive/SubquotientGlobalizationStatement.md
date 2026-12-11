# Hilbert globalization of a subquotient of a Harish-Chandra module

`Langlands.RealReductive.SubquotientGlobalizationStatement` is item S5.3d of the design note
`notes/representation/real-reductive-groups-design.md`. A subquotient of the Harish-Chandra
module of an admissible Hilbert representation, on which the maximal compact subgroup acts
unitarily, is itself the Harish-Chandra module of such a representation.

## Statement

Let `R` be a real reductive group of inner type and `π` a Hilbert representation of `G`
(`HilbertRepresentation`) such that

- `π` is admissible for `K = R.maximalCompact` (`Langlands.Archimedean.IsAdmissible`: every
  continuous matrix representation of `K` has a finite-dimensional space of intertwiners
  with the restriction of `π` to `K`, that is, finite `K`-multiplicities);
- every element of `K` acts by an operator preserving the inner product (the same form as in
  `NormalizedInductionCompactUnitaryStatement`).

Let `ρ`, `dπ` be compact and Lie algebra actions on the smooth `K`-finite vectors
`harishChandraSpace R π.toFrechet` that make them the Harish-Chandra module of `π`
(`IsHarishChandraModuleOf`), viewed as a `GKModule` by `GKModule.ofRepresentation`. Let `W` and
`X` be `(𝔤_ℂ, K)`-modules with an injective intertwiner `i` from `W` into this Harish-Chandra
module and a surjective intertwiner `q : W → X`. Then there is a Hilbert representation `π'` on
a space in the universe of `π`, with Harish-Chandra module actions `ρ'`, `dπ'`, such that `π'` is
admissible for `K`, `K` acts on it preserving the inner product, and `X` is equivalent to its
Harish-Chandra module (`GKModule.IsEquivalent`: a linear isomorphism intertwining both actions).

## Mathematical content

With `U = i(W)` and `U₀ = i(ker q)`, the module `X` is isomorphic to `U/U₀`. The closures of
`U₀ ⊆ U` in the Hilbert space are `G`-invariant: their `K`-finite vectors are `Z(𝔤)`-finite by
admissibility, so they are analytic and their matrix coefficients are determined by the
`(𝔤, K)`-action (Wallach 1988, Theorem 3.4.9, printed p. 85; design-note item S2.10), which gives
invariance under the identity component `G⁰` (Wallach 1988, Proposition 1.6.6, printed
pp. 34–35), and `G = K G⁰`. The representation `π'` is the quotient of the closure of `U` by the
closure of `U₀`, realized on the orthogonal complement of the second in the first; this
complement is `K`-stable because `K` acts unitarily. The `K`-isotypic projections are continuous,
so the isotypic components of the closures are those of `U` and `U₀`, finite-dimensional by
admissibility; hence the Harish-Chandra module of `π'` is `U/U₀ ≅ X`, and `π'` is admissible.
This is the closure argument of Wallach 1988, 3.4.10–3.4.12, printed pp. 85–86, as it is used
in the proof of Theorem 3.8.3, printed pp. 98–99, where an irreducible subquotient of a
principal series is realized on a Hilbert space.

Admissibility and the unitarity of `K` hold for the normalized principal series induced from a
finite-dimensional representation of the zero Levi subgroup: these are
`normalizedInductionAdmissible` and `normalizedInductionCompactUnitary`. The design note uses
the statement after the algebraic subquotient theorem (`AlgebraicSubquotientTheoremStatement`)
to realize an irreducible `(𝔤, K)`-module as the Harish-Chandra module of a Hilbert
representation (item S5.3a).
