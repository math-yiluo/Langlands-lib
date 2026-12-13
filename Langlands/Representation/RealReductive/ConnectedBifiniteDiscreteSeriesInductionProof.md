# Infinitesimal induction from tempered bifinite coefficients

`connectedBifiniteDiscreteSeriesInduction` proves
`ConnectedBifiniteDiscreteSeriesInductionStatement`. Let the group be
connected and equal to its zero group. For an irreducible admissible Hilbert
representation, assume that each compact-bifinite coefficient formed from a
compact-finite vector and a continuous linear functional belongs to every
real \(L^p\) with \(p>2\). The canonical Harish-Chandra module then embeds
in the module of a normalized induction from a discrete series of a zero
Levi, with imaginary parameter. The theorem supplies a nonzero intertwiner,
which is injective by irreducibility. The original Hilbert norm need not be
invariant.

## Proof

The proof applies `connectedBifiniteInductionReduction`. It uses
`coefficientAsymptotics` in three places.

1. `casselmanNilradicalQuotientReduction` gives nonzero finite-dimensional
   ordinary minimal coinvariants. Osborne's finite generation gives finite
   dimension. For nonvanishing, the algebraic subquotient theorem and
   subquotient globalization reduce to a Hilbert representation where the
   vanishing argument applies to the chamber expansion.
2. `discreteSeriesRealizationReduction` globalizes the module using the
   algebraic subquotient theorem and obtains square integrability from the
   strict exponent inequalities. The principal series in this step uses
   inducing universe `0`, whereas the coinvariant argument uses `w`. The
   resulting discrete series has carrier universe `w`.
3. In `connectedBifiniteInductionReduction`, the integrability criterion
   and regrouping on faces give decay along a ray after normalization by
   a strictly growing parameter. A negative ordinary exponent would give
   such a parameter by the extremal face construction, contradicting the
   nonzero leading coefficient obtained by dual induction. The imaginary
   face then gives a quotient satisfying the strict criterion on its zero
   Levi. Realization and Frobenius reciprocity yield the intertwiner.

## References

The implication is Knapp, *Representation Theory of Semisimple Groups*
(1986), Theorem 8.53(a) to (c), printed p. 260, in the conventions of
printed pp. 215 and 226. For the face construction and leading coefficient
see Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), IV.3.4–3.5
and IV.4.4(1), printed pp. 82–84.
