# Paired transfer from Laurent series over the target residue field

Let $F$ be a nonarchimedean local field, $k$ its residue field and $p$
the characteristic of $k$. Fix a common unramified quotient $\Gamma$
and a nonstandard Levi pair. Start with two unramified stable Lie
families over $F$, using frames identified by the isogeny. The source
field in `PairedLaurentTransferStatement` is $k((t))$. The construction
`ComparisonFields.laurent` supplies its quotient and the two label
fields, using the same residue cardinality on both sides.

The cutoff is the maximum of `pairedPrimeBound` and $|\Gamma|$. It is
independent of the regular parameters. It includes the rank bound for
the individual comparisons and the character indices and Weyl orders
in `parameterModulus`. Assume an invariant integral Levi cut and
chamber functional on the first side. Assume `LocalModelInputs` on the
Laurent series field for all rows of the two target diagrams, the two
weighted facet independence assertions, the ordinary kernel assertion
and toral integrality. These are inputs to this result.

The assertion produces two source families, both regular parameter
maps, and compatible measure systems. The maps preserve the matching
relation in both directions, with coverage of each graph. With the
chosen reduction measures the two stable values agree separately on
every match. For each pair of target parameters with the original
measures paired in the sense of `PairedAt`, there is a matching source
pair and a single positive factor multiplying both source values to
give the two original target values. This factor may depend on the
pair.

The last implication assumes frame invariance and the integral local
identity of Halleck-Dubé, *The weighted fundamental lemma for non-split
groups*, Theorem 17.9, for the chosen source families. It gives the
regular identity for the target reduction measures and the coefficient
equation at every pair with the original paired measures. This is a
specialization of `EqualCharPairedTransferStatement` using the diagram
construction of `PairedSourceModelsStatement` and the common scaling
in `PairedAtTransferStatement`.
