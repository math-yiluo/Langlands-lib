# Comparing an auxiliary place from root product orders

This is a reduction for the auxiliary comparisons of Halleck-Dubé,
§16.4, Lemmas 16.17 and 16.22, in the common finite quotient setting of
`AuxiliaryPlace`. Write $M$ for the ambient Levi roots and $S$ for the
inducing subsystem. An induced row with roots $R$ has $R\cap M=S$.
Consequently every root of that row outside its base corresponds to a
root outside $M$. `InducedDatum.restrict_unit_levi` applies this to the
root values of a restricted toral point.

`comparisonOfLeviUnit` uses this intersection for each induced and lower
row. Unit values outside $M$ imply constant heights in the original
family and all these rows. The common nonzero mass therefore suffices for
comparison. In particular, roots of $M$ outside $S$ may have positive
order.

For an integral regular parameter `comparison_of_orders` assumes one of
two order conditions on products over signed roots. If the product outside
$M$ has order zero, each of its factors has order zero by integrality.
Otherwise the stated second case requires order zero on $M$ and order two
on its complement. In this case `transverse_value_of_orders` gives an
exceptional root outside $M$ with value in the base field of order one.
`comparisonOfTransverse` then applies. The common nonzero mass is assumed
in both cases. The second case requires agreement of the root Levi values
for such a transverse pair, and uses the prime-to-Weyl-order hypothesis
in detecting that pair. The dichotomy and the scalar integral agreements
are inputs to this result.
