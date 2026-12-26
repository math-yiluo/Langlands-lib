# Projection on the outside fixed vectors

`adelicStableProjection` proves `AdelicStableProjectionStatement`. Its four
assertions are proved in the order of the statement.

## The two test facts

`AdelicTwist.Stability.Decomposed.isUnitOff` gives the first assertion. A
product with the prescribed units is, on the set where every coordinate
outside $V$ lies in its level, the product of the displayed factors. That
product depends only on the infinite component and the coordinates at the
places of $V$, which is the form required by `IsUnitOff`.

`LeftSpherical.unramified` gives the second assertion. For a left spherical
test, left invariance of Haar measure gives an image fixed by the entire
outside level. The proof evaluates the operator on a vector and then against
each continuous functional. A nonzero operator thus gives a nonzero fixed
vector, so the representation is unramified off $V$.

## Stability of the projected traces

Take `AdelicSpectrum.nullHull` to consist of tests whose character vectors
lie in the span of the vectors of null products from all admissible levels.
The trace vanishes there by `trace_eq_zero_of_values_mem`. The row hypotheses
make this span invariant under the diagonal action of each peak multiplier
(`AdelicSpectrum.RowPeaks.nullHull`). On a nonzero generator a null factor at
a finite place is unchanged, and at infinity the detecting rows acquire only
scalar factors. A zero test has zero integrated operator. Span induction and
realization of multipliers on tests therefore give `AdmitsPeaks` on
`nullHull`. Multiplier separation (`adelicMultiplierSeparation`, with the test
types of `adelicTestTypes`) now annihilates the trace at each infinitesimal
character there.

Fix a null product at $V$ and an outside Hecke function $b$. Insertion of $b$
into the product (`SphericalInsertion`) retains its null factor in the given
span, even if it displays new places; this is the private lemma
`insert_null`. Apply `sum_at_test` to the resulting left spherical test using
the fixed-vector assertion above. The scalar action
(`trace_part_of_hecke`) identifies this zero sum as the linear combination of
the outside characters, evaluated at $b$, with the original projected traces
as coefficients. The original product has outside units, so `adelicUnitSum`
gives finite support of these coefficients at fixed infinitesimal character.
Linear independence of algebra homomorphisms (the private lemma
`character_separation`) kills the individual coefficients, which is the
third assertion.

## The converse

The fourth assertion uses only semi-finiteness. On a null product at $V$,
which has outside units, `adelicUnitSum` writes the trace as the sum over
$\nu$ of the sums over $c$ of the projected traces. Each projected trace
vanishes there by hypothesis, so the trace vanishes.
