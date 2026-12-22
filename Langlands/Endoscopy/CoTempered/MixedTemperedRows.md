# Tempered rows of a mixed packet

The tempered case of Lemma 7.6.1 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, pp. 133–135, compares inductions of one or two distinct
members with the same tempered parameter. This module separates that part of
`MixedRealizationProof` from the induction on the tempered base of a standard
module. The separation allows a different description of the base, for
example when its extension is the split plane.

Fix the presentation $q$ of the mixed induction and its decomposition $N$.
`admissibleIndex` gives the equivalence of the summand indices at an admissible
class before and after applying `MixedAubert.counts`. The added coordinate is
a proof of admissibility.

Given a splitting of the induction, `summands_of_character` takes a character
identity on all tests and recovers the multiset of irreducible classes. Apply
`Summands.trace_scalar` to the identity map, reindex by `admissibleIndex`, and
use linear independence on the ambient group to equate the two formal sums.
The coefficients are the counts of each class. Forget admissibility only
after this equality of multisets.

`TemperedInduction.rows` chooses a common packet for a fixed parameter $\phi$
using the tempered comparison in `MixedRealization.TemperedInduction`.
It uses the empty multiset if the parameter is absent. Otherwise the packet
is multiplicity free, and its occurrences are indexed by the disjoint union
of summand indices in the comparison presentation. The character calculation
identifies the row belonging to each inducing class with its row in this
union. Distinct classes give distinct rows. `subfamily_le` expands a multiset
as a sum of singletons and bounds the sum of any subset of rows by the whole
multiset. Apply this to one row or to a pair of distinct rows.

Finally `TemperedInduction.bounds` extends the resulting multiset assignment
along the injective map $\phi\mapsto M.\mathrm{extend}(\phi)$. It gives
`TemperedBounds` on the support of the residual packet and identifies the
parameter of each induced summand. No presentation of the inner induction
enters these arguments.
