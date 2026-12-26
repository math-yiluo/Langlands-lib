# Passing the noncentral comparison to a central character

This is the central character step in Arthur, *A stable trace formula
II*, §2, pp. 22–25, using the test projection of *A stable trace formula
I*, §2, pp. 24–25. The two settings of `CharacterReduction` are on
the same group and at the same places. The first has the identity
extension and rank-zero torus. The second has the given central data.
Both use the same solution of the coefficient system.

`root` puts each admissible family of translates of an actual test and
its projection in the relation of `PeriodTransfers`. `liftable` also
requires all translates to annihilate the central ordinary indices.
In the quasi-split case, a stably null target test must have a lift with
stably null translates. The direction of the vanishing condition is
explained in `NoncentralForms`.

`forms` applies the trivial-data comparison to each translate. Equality
of the integrands in (2.5) and (2.6) gives equality of the two projected
values. For a stably null test, the integrand of (2.7) vanishes and
the projected residual is zero. The quotient integral is taken with
the measure paired with the Haar measure in the test projection.
`reduce` then applies noncentral extraction.

This proves a reduction. In addition to the trivial-data comparison it
uses the invariant period identity, transfer conditions, coverage of
the smaller cases, the induction hypothesis on those cases, coefficient
recursion inputs, Weyl constancy, the stable span property and local
interpolation by liftable tests. Existence of this interpolation and
the analytic identities is not asserted.
