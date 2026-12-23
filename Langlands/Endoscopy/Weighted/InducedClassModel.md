# Class coefficients in retained induced Lie integrals

For the splitting and cancellation in Halleck-Dubé, Lemmas 16.14–16.15,
pp. 154–155, the retained integral at a smaller induced node must agree
with a Levi restriction of the larger integral. This module gives a
derived criterion allowing a complex coefficient on each rational class.
The local orbital integrals themselves use standard measures.

`InducedBlocks.ClassModel` identifies the retained block with the local
Lie family at the restricted parameter with the specified coefficients.
`ClassModel.Match` consists of a direction cutting out the intermediate
Levi, a face identification preserving the base Levi, coincidence of
restricted rational characters in the common integral character lattice,
and equality of coefficients under the bijection of rational classes.

`Match.heights` uses the two induced lattice maps to identify the fixed
flats with the same ambient base Levi flat. Equality of the lattice
characters therefore gives the required real evaluations, and the
character test proves equality of height ranges. `Match.value` identifies
the relative spaces by `InducedDatum.relative_nodeAt`, applies the
comparison of standard sums with the given class coefficients and reads
the result as the intermediate Levi value.

`compatible_of_classMatched` combines matches at every strict restriction
with compatibility of the removed values. At the top cut the indices are
unchanged. `PeelBlocks.equation_of_classMatched` applies the resulting
compatibility in the coefficient-one case. It still assumes the two
comparisons on the whole and removed sets, the removed value agreements
and nonvanishing of the removed bottom value.
