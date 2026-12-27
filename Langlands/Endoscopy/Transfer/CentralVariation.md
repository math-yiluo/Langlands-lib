# Local invariance along linked central translations

Fix a nonarchimedean local field of characteristic zero and a local matching
package $B$. Let $H$ be a subgroup of the product of the source and auxiliary
target centres, with each $(z,w)\in H$ linked for the norm. A matching pair
$(\delta,p)$ then moves through matching pairs by
$(\delta,p)\mapsto(w\delta,zp)$, by `CentralNormStatement`.

`CentralVariation B H` asks for `Bifactor.Variation` at the identity along
each such map into the matching locus. This involves motions of the root
arguments and identifications of the root terms near the identity. For the
pairing against a fixed base pair it involves a small change of cycle through
a nonarchimedean group with continuous pairing character, and a local
identification of pairing data. The base pair and the variation data may
depend on the starting pair. The condition quantifies over lifts to the
matching locus so that it can be expressed independently of a proof of
linkage.

`CentralVariationStatement` draws two conclusions, assuming the central norm,
centralizer norm and linked measure statements.

* For a fixed row and a fixed source test, the matching row evaluated on that
  test is unchanged by all sufficiently small elements of $H$. The target
  row moves by $w$. The neighbourhood can depend on the row and the test.
* Assume also `CentralCocharacterStatement`, `MatchingStatement` and
  `ConstantTermStatement`. Given a relevant Levi and aligned directions,
  impose the variation condition on the lower matching package along the
  image of the two directions taken together. Then the two constant terms of
  any matching pair of tests match on **all** lower rows.

The first implication combines the translated row formula of
`LinkedMeasuresStatement` with `LocalMatching.extend_constant` on the finitely
many representatives of one row. The second uses the cofinite set of
parameters giving common rows and local constancy of the stable orbital.
This gives a criterion without uniform variation over all matching pairs,
a separate source measure condition, or a lower transfer existence assumption.
Existence of aligned directions and verification of the variation data are
outside the statement.
