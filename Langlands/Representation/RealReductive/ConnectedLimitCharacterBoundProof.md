# The uniform Weyl numerator bound for connected limits of discrete series

For an irreducible Hilbert realization of a limit of discrete series and any
Borel Haar measure on the zero group, `connectedLimitCharacterBound` gives a
regular character $\Theta$ representing the trace on all tests and one
constant $M\geq 0$ such that
$$
  |D(g)|^{1/2}\,|\Theta(g)|\leq M
$$
for every regular $g$. Here $D$ is the Weyl discriminant. This is the
numerator estimate used in A. W. Knapp, *Representation Theory of Semisimple
Groups* (1986), Theorem 12.26(a), printed pp. 460–462. The proof allows a
nonunitary Hilbert realization and makes no nondegeneracy assumption.

## Trace identity on all tests

`IsLimitOfDiscreteSeries.exists_bounded_character_of_exponents` in
`ConnectedLimitRegularCharacter` supplies the character and reduces the
uniform bound to a condition on local regular trace densities. The compact
Cartan in the limit data makes the zero group the full group and the split
component trivial. Use the Borel structure on the ambient group and transport
the given Haar measure along the full-slice equivalence.

The multiplicity bound passes from the discrete series through the tensoring
image and gives trace-class integrated actions. The invariant trace
eigendistribution has a smooth representative on the regular locus. For the
character theory see Knapp, Theorems 8.1 and 10.2, printed pp. 205 and
333–334, and Theorem 10.36, printed p. 372. To extend the integration
identity, the Lean proof uses a local bound for the weighted representative
together with the Casimir eigen-equation. At points where kernel and range of
the conjugation difference are complementary, `HarishChandraSplitBoundExtension`
gives a locally integrable Haar representative across the point.
`ConnectedLimitRegularHaar` uses conjugation to extend to all points. This
establishes the trace identity even for tests whose support meets the singular
set.

## Signs of the exponents

`hasNonpositiveCartanExponents_of_seedComparison` in
`ConnectedLimitExponentTransfer` uses one discrete-series character of
regular parameter $\lambda+\mu$ and a finite-dimensional tensor factor of
lowest weight $-\mu$. The comparison parameter is $\lambda$. Both forms
are dominant for the given positive system and imaginary on the compact
Cartan. The compact character formula fixes the central character by
evaluation at a point of nonvanishing. The regular eigenfunction equations
then give numerator germs indexed by the Weyl orbit on every Cartan.

`exists_signed_cartanSliceNumerator` in `SignedCartanNumerator` applies
induction on split dimension, following the comparison in Knapp, Theorem
12.6, printed pp. 434–436. The proof uses coroot normals because the dual
chamber directions in (12.17) on p. 435 need not be roots. At a regular
point $k\exp d$, the real roots fixed by $k$ define the chamber containing
$d$. The polynomial bound for the discrete-series character gives
nonpositive rates on each chamber ray for the original nonzero terms.
A small generic shift in the compact direction lets the germ continue
through the open chamber to the split side of each defining wall.

At a real wall, descent of the Casimir
equation to the rank-one slice compares the normal derivatives of the
split and compact numerators up to a nonzero constant. The inverse Cayley
transform carries both parameters to an adjacent Cartan of smaller split
dimension and preserves the rates along the face. Where a translated rate is positive on the
common face, the adjacent coefficients vanish by induction, so matching
forces equality of the two reflected coefficients in the expansion based at $k$.

For a fixed direction in the closed chamber, choose among nonzero terms of
positive translated rate one maximizing the original rate at an interior
point. Some wall normal has negative original rate, by the chamber duality
argument and the original ray bound. Dominance gives nonpositive translated
rate on this normal. Projection to its wall preserves positivity and stays
in the closed chamber. The reflected coefficient is therefore nonzero, and
reflection strictly increases the original rate at the interior point while
preserving positivity of the translated rate in the chosen direction. This
contradicts maximality.

For each Cartan, simultaneous transport of weights and coroot data gives
one family of exponents for the limit. The central projectors in
`ConnectedLimitSeedProjectors` select the target character from the tensor
product. Uniqueness of the weight shift ensures that every surviving term
comes from a nonzero original coefficient. Hence its real exponent is
nonpositive on the split part of the base point. This uses the translation
argument of Knapp, printed pp. 379–381 and 460–462.

## One constant for all Cartans

`CartanSliceUniformBound` combines the signs with conjugation invariance.
Near each compact factor the regular exponential coordinates, allowing
arbitrary split displacement, are covered by finitely many convex sets.
On each set, group terms with identical exponents. Uniqueness of exponential
sums on open sets makes the grouped coefficients constant throughout the
set. The sign condition bounds the modulus of every contributing exponential
by its modulus on a fixed compact set of starting coordinates. Opposite
root pairing identifies the absolute denominator with $|D|^{1/2}$.
Compactness of the compact factor gives one bound per Cartan, uniform in
the split direction. Finally finitely many Cartans meet every regular
conjugacy class. The sum of their nonnegative bounds works everywhere.
