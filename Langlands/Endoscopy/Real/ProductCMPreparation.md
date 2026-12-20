# Local rows from the same CM characters

Fix a shape, a totally real number field $K$, and one auxiliary CM field
for each row with negative determinant sign. The fields have pairwise
disjoint ramification sets. `CM.Preparation` records the arithmetic data
used at a balanced scale when the compact torus tests consist of the two
diagonal signs.

## Choosing the fields and characters

`CM.exists_family` first applies `Family.exists_split` with any prescribed
finite set of base primes. Each field splits at all of them, so the union
of the ramification sets avoids the prescribed primes. The family can be
kept fixed for all the subsequent choices of weights, distinguished place,
central tests and scale subject to balance and the sign hypothesis.

For `Family.prepare`, restrict this family to its orthogonal planes and
apply `Family.globalize`. This produces one Hecke character on each of
these CM fields with the indicated exponents. It is trivial on ideles
from $K$, has the required local correction at the selected prime, and
the correction restricts to the given finite central test. The first two
character properties allow `Family.localPairs` to construct the finite
pairs at every place. `Preparation.regular` applies `Realized.regular`
to show that each character differs from its conjugate.

## Reading off the local classes

* At a real place, `Preparation.real` uses the induction of the actual
  complex component for each orthogonal plane. It uses the canonical sign
  and angular models for lines and symplectic planes. `Preparation.real_eq`
  identifies the resulting rows with `realRows` at the original weights
  at the distinguished place and the common scaled weights elsewhere.
  The proof uses `Realized.realRow_eq` at the complex place corresponding
  to the given real place under restriction.
* At a finite place, `Preparation.finite` uses the local pairs from the
  same characters, the line determinants and supplied symplectic Satake
  values. By `Family.finiteRows_eq` the result is independent of the choices
  of local pairs for fixed characters, and is unchanged by inverting any
  of the symplectic values. This is `Preparation.finite_eq`.

These local classes give prescriptions for global representations. Their
cuspidal realization is a further condition.
