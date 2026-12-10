# Unitary parabolic induction preserves temperedness

`UnitaryInductionTemperedStatement` concerns a parabolic pair `P` of a
linear real reductive group `R` of inner type. The inducing representation
`σ` is unitary on `M = P.zeroLevi` and tempered on its zero group in the
sense of `IsTempered`. For every imaginary exponent `ν` the normalized
induction is tempered on `R.zeroGroup`. Each predicate uses a Haar measure
on its zero group.

Knapp, *Representation Theory of Semisimple Groups*, §VII.11, property (2),
printed p. 198 (1986), establishes the irreducible inducing case using the
bound by the spherical function `Ξ`. The broader formulation permits any
unitary inducing representation satisfying the `L^{2+ε}` condition.

Cowling–Haagerup–Howe, *Almost L² matrix coefficients*, Theorem 1, printed
p. 98 (1988), gives weak containment in the regular representation on the
cyclic space of each `K`-finite vector. Density of these vectors gives weak
containment for the whole representation. On the zero group of `G`, the
inducing subgroup is `M(A ∩ ⁰G)N`. Here `M` has compact centre and equals
its own zero group. The imaginary exponent defines a unitary character of
the abelian factor. Its tensor product with `σ` is weakly contained in the
regular representation of the quotient by `N`. The inflation of that
regular representation is induction of the trivial representation of
`N`, which is weakly contained in the regular representation of `N` by
amenability. Two applications of Fell's preservation of weak containment
under unitary induction, first to the parabolic and then to `⁰G`, give
weak containment in the regular representation of `⁰G`. The source for
this preservation is Fell, *Weak containment and induced representations
of groups*, Theorem 4.2, printed p. 260 (1962). [Cowling–Haagerup–Howe](https://doi.org/10.1515/crll.1988.387.97), [Fell](https://doi.org/10.4153/CJM-1962-016-6)

Theorem 2 of Cowling–Haagerup–Howe, printed pp. 99–100, gives `Ξ`
majorization for the `K`-finite coefficients of a weakly contained
representation, with `Ξ` in every `L^{2+ε}`. On the zero group this
estimate is used on the semisimple part of the identity component. The
compact central factor has finite measure, and the finitely many
components are handled by translating the coefficient vectors by
representatives in `K`. This argument gives the coefficient conclusion
without requiring irreducibility of `σ`.

The discrete-series implication in design item S6.3 is already supplied by
`isTempered_of_isDiscreteSeries` in `Tempered`, for every `R` under the same
coefficient predicates. It uses boundedness of unitary matrix coefficients
and `L² ∩ L∞ ⊆ L^{2+ε}`.
