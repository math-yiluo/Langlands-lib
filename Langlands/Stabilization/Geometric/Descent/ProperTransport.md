# Comparing the proper terms in the elliptic forms

James Arthur, *A stable trace formula II. Global descent formulas*, §2,
pp. 20–22, chooses $\widetilde G'$ as the auxiliary group for $G'$,
compares the transfers and uses (2.2) in the proper sum of (7.5) of
*A stable trace formula I*. `ProperTransport.proper` gives the equality
of these contributions for a solution of the geometric coefficient
recursion.

## Data of the comparison

The two source settings belong to one `CoefficientSystem` over a
number field. `WeightCoordinates` provides global coefficient data on
the precise elliptic representatives of a list of proper transfers.
Its weight at each entry must be the Arthur coefficient of that entry.
`WeightCoordinates.of_realized` obtains this normalization from
`GeometricSetting.Realized` by using the global data of each realized
representative.

`ProperTransport` takes a map on tests, a bijection of the two lists of
proper representatives and `ExtensionWeight` diagrams on corresponding
entries. Corresponding terms must have the same `next` setting, including
the auxiliary group, central data, places, tests and basis. This is the
common auxiliary choice in the argument. For an admissible test and its
lift, any two matching representatives must agree modulo the stable
kernel after identifying the settings. This condition is on transfers of
tests and is independent of the solution of the recursion. The module
does not construct the correspondence or prove the local transfer
identity for a given extension.

## Proof

`weight` applies (2.2) in the form `ExtensionWeight.coefficient`.
`lower_eq` uses `CoefficientSystem.IsSolution` to express the lower form
in terms of the residual coefficients on the smaller setting, restricted
to its stable labels and set to zero outside admissibility.
`auxiliary_congr` compares these sums term by term. A stable label
annihilates the difference of the tests, and the coefficient is the same
value of the same smaller family. This proves `lower` without a global
comparison hypothesis on either source.

Assume `CoefficientSystem.Inputs` and the matching conditions
`ProperTransfers.Matches` on both lists. The support theorem
`coefficientInduction` supplies local finiteness and the bounded
preimage conditions needed by `properExpansion`. Choose matching tests
and apply that expansion twice. Reindex the outer sum by the bijection
of representatives and apply `weight` and `lower`. The result compares
the sums of the distribution blocks `properSum elliptic`. The
distinguished term for a quasi-split source is excluded on both sides.
