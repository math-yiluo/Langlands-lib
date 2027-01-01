# Transport of a product row on added generators

Arthur's *A stable trace formula I*, §8, (8.1) writes the transfer of
unramified classes in ordinary coordinates. This construction uses that
description at a single reference product and derives the other product
comparisons from ordinary orbital equalities. It combines
`WeylProductLevels`, `AddedGeneratorTransfer`, `AddedPairGenerators` and
`WeylOrbitalClasses` for the reference criterion of `ArithmeticWeylRows`.

Fix product levels and changes of presentation, an orbital action and
one class of the original Weyl quotient. At a product position,
`Reindex` asks for a map from its added generator indices to those of
the base. Two comparisons use the same map.

* The source tests have equal ordinary orbital integrals under the
  class equivalence `atPosition`.
* For every visible reference label, pull the two corresponding target
  generators to the common presentation. There the ordinary orbital
  integrals agree at every bounded class.

Given a transfer vector at a visible reference label, `transferred`
takes the span of the generator pairs with this transfer law.
`productPairs` uses `ProductLevels.source` to apply the first comparison
at the selected label. The second comparison implies equality of the
common stable orbital values by the transfer law of that presentation.
The resulting matches on generators extend by linearity to their span,
which covers the finite Hecke tests at the new product position.

`Coordinate` supplies the arithmetic label, equivalence of ordinary
classes, row calculation and weighted integral at the base. It also
specifies the arithmetic transport for extension generators and the
flag coordinates at orbit representatives. `Coordinate.toReference`
applies `ProductLevels.realizes` to the row calculation and uses
`productPairs` at each position. Thus `references` gives the reference
criterion under the representative weight formula, the indicated
coordinates, a generating set for the extension action and `Reindex`
at every product position. It leaves the ordinary orbital comparisons
and the arithmetic data as hypotheses.
