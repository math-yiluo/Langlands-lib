# Induction for weighted facet reductions

Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §7.3, p. 1812, specifies an additional induction on
the datum to account for the intermediate Levis in Propositions 5.6 and
6.9. The unweighted induction appears in *Endoscopie et changement de
caractéristique*, preprint §7.2, pp. 62–63.

`FacetInduction.compare` proves the induction step from geometric
identities to equality of two evaluations. Its index set can include the
ordinary class and the facet function. A `FacetDepth` records just the
absolute root datum, the unquotiented toral label and a test depth
\(n/e\) with \(n\) integral and \(e\) a positive integer. The proof
uses three nested strong inductions.

1. The number of absolute roots decreases for a proper subsystem.
   `roots_lt` uses an injective map of roots missing at least one root.
   Thus a strict Levi correction can have any label and any test depth.
2. For equal numbers of roots, descent at the first toral depth uses a
   shorter label. This covers the case where removal of a central leading
   term leaves the whole root system. `descends_of_shorter` only needs an
   embedding of root sets and the strict inequality of lengths.
3. If the first toral depth \(r\) exceeds the test depth, the ambient
   contribution from raising the depth keeps the first toral depth,
   the length and the grid. The natural number
   \(\max(0,\lceil re-n\rceil)\) strictly decreases because the new
   level is at least \(n+1\). `distance_lt` includes the case of a step
   past \(r\). No integrality of \(re\) is needed.

The inputs are equality for an empty label, vanishing when the test
depth exceeds the first toral depth, and common finite expansions in
the other two cases. `Expansion.of_balance` isolates an ambient term
appearing with coefficient one on the left of a descent identity.
It subtracts the coefficients of the other left-hand terms on the
union of the two finite supports. This also works when a term occurs
on both sides. `Expansion.eq` then applies the induction hypotheses
to the terms of the resulting sum.

The induction is conditional. Proving the support and empty-label
cases and constructing the expansions for orbital integrals require
the local geometry and the compatibility of ordinary labels with
restriction in §7.2 of the weighted paper.
