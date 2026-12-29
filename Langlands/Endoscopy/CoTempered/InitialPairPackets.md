# Weighted packet comparisons for a length-one insertion

For the odd case of AGIKMS (arXiv:2410.13504v3), Lemma 7.2.2(3), printed
pp. 123–124, adjoining two copies of a length-one block leads to a comparison
of component characters. Section 7.3 uses the resulting signs in the scalar
equation. `InitialPairPacketsStatement` is a derived reduction of the packet
part of `InitialGeometry` on a bounded table.

## Assumptions

Use the five parameter realization inputs of `InitialPairRowsStatement`,
the presentation counts and pair multiplicity statements, a tensor catalog,
packet coordinates, ordinary determinants, standard range and presentation
at every key. The split degree-zero group is trivial. The Jacquet data use
a p-adic field with the indicated topology and valuation. Fix a position at
a tempered key labeled `(b,1)` and write `c` for its catalog block. Assume
the cross-key comparison and dimension formula `Names`. Eligibility of a
good tempered occurrence on this line means that `c` has good type there.

All good tempered occurrences have degree at most the tower cap. Assume
bijective pairings at every tempered key up to the cap, and unitary members
at good tempered occurrences strictly below it. At good tempered keys with
a one-factor presentation by `c`, assume `O.Compatible` (splittings and
restriction of pairings for the presentations of that key). The ordinary
Levi models are compared by `InitialPairRows.Charts`. The length-one GL
representation is irreducible and admissible. Require the induction topology
at each listed Levi of its rank and the actual induction counts for `Q.A b`.

`Binary` concerns only rank one over a split degree-zero source, with target
the split plane carrying exactly two copies of `(b,1)`. Require ECR1, an
abelian identity subgroup of index two and a listed Levi with trivial radical
and parabolic equal to that subgroup. For an index-two presentation require
a conjugation-invariant character, the matching tests of `InitialBinaryTests`
and a GL eigenvector of this character along the Levi projection.

## Conclusion

`InitialGeometry.Packets` gives the local equivalence of names and blocks,
bijective pairings, eligibility whenever the label occurs, and unitarity at
eligible sources with room to raise. For each such source it gives a larger
occurrence, and for each eligible target with two copies it gives a smaller
one. In both directions `InitialTableLine.Addition` includes a component map
respecting equal labels and the equality of the weighted induction column
sum with the target packet sum for every source component. The statement
leaves the transfer, model and tempered packet inputs explicit. The sign
calculation and the scalar equation require further steps.
