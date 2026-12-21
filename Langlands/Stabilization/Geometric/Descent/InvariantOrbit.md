# The invariant unipotent orbit and its sum

In *A stable trace formula II. Global descent formulas*, §1, pp. 11–12,
Arthur describes the unipotent index on a connected component and sums
over its orbit in (1.4). The same ambiguity occurs in (2.8), p. 25. The
following construction uses the geometric tests and the invariant basis
of the coefficient problem at $S$.

## Indices and tests

Let a tuple $k$ of local components of $H$ realize the local descendant
of $x$ in the sense of `LocalDescendant`. `ΓunipAt k` consists of all
indices in the invariant basis whose semisimple orbit is the orbit of
$1$ in component $k$, including nonorbital indices. Every unipotent
index belongs to exactly one such set. Indeed the identity representative
in an orbit determines its component label. The linear forms on the
chosen set are distinct by `invariant_injOn_unip`.

`testValues` records a test on this component, using `pointsEquiv` to
identify it with the kernel of the lifted component projection. It sets
the value to zero off the height subgroup. This is an encoding of the
values of a function on a subset. It makes no assertion of smoothness of
an extension by zero. On the subgroup the original values are recovered
exactly. All comparisons use the same test space and normalization.

## Orbit and multiplicities

`invariantOrbit` is the set of indices whose distributions agree on
all tests with the given distribution evaluated on tests pulled back by
some lifted conjugator. `ConjugationCompatible` is required for these
specific test values and basis forms. In particular it requires existence
of test pullbacks and preservation of the normalized set of forms. Those
properties do not follow from the axioms of `DistributionBasis` alone.

By `DistributionAction` this set equals the orbit of the finite rational
component group. Two such sets coincide exactly when one representative
belongs to the other set. `invariantOrbitSum` adds the values of a
function on the invariant basis over the finite set, with no repetition
for stabilizers. The orbit criterion proves independence of the chosen
representative. If all the full local centralizers are connected, the
scheme component groups have trivial point groups and the rational groups
inject into them. Thus both products are trivial and the sum is just the
value at the chosen index. This calculation concerns the inner orbit sum.
It does not supply the global coefficient descent identity.
