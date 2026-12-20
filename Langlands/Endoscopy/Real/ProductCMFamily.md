# Auxiliary CM fields and Hecke characters for all orthogonal planes

`ProductGlobalization.CM.Family K I` assigns an `AuxiliaryField K` to each
index of `I` with pairwise disjoint sets of ramified finite places of `K`.
Here `L.ramified` consists of places with some ramification index different
from one in `L.E`. This finite family construction lets the sign correction
be made independently at each orthogonal plane while controlling the
number of ramified quadratic extensions at a finite place.

## Fields

`Family.exists_split` works for a totally real number field `K`, any finite
index type `I` and any finite set `S` of finite places of `K`. Every field
in the resulting family splits throughout `S`. For the induction on finite
types, adjoining an index amounts to passing from `J` to `Option J`.
Take the union of the old ramification sets, which are finite by
`eventually_ramificationIdx_eq_one`. Apply `AuxiliaryField.exists_split`
to its union with `S`. Local degree one gives ramification index one by
the local degree formula. This proves disjointness with every previous
field. Relabeling along an equivalence preserves both conditions.

`Family.sparse` says that at each finite place at most one field ramifies.
Since the chosen prime of each field has index two, the assignment of
these primes to the indices is injective.

## Characters

`Orthogonal s` indexes exactly the orthogonal planes of a `Shape`.
`Family.globalize` takes any family on this index type, a balanced scale
and central tests satisfying `Signs` at each such plane. It chooses a
Hecke character on each field by `Radical.globalize`, using the two-prime
torsion bound in `AuxiliaryField.torsion_eq_two`. The fields can thus be
fixed before varying the scale. For each character the conclusion includes
`Realized` with the prescribed exponents, triviality on the ideles of `K`,
the local ratio formula at the chosen place, and equality of the local
correction on the central tests with their prescribed finite character.
The passage to standard local parameters requires a further transfer argument.
