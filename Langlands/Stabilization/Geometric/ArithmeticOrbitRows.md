# Arithmetic rows from representative flags

The matrix extension sum in Arthur's *On the transfer of distributions.
Weighted orbital integrals*, proof of Lemma 9.2, (9.14), pp. 91–94,
uses representative positions on the group side. The comparison with
products uses the unramified recursion of *A stable trace formula I*,
§8, (8.1)–(8.2), pp. 104–106. This module combines the arithmetic tests
of `ArithmeticFlagRows` with the conjugation calculation of
`StableExtensionTransport` at these positions.

## From ordinary tests to a global row

An `ArithmeticOrbit` uses the measured product integrals, the full
extension list, the actions and the identifications of fixed centres at
the marked positions. The coefficient normalization is the global
$i$ for the ambient and Levi data. For each label require comparisons
for conjugations generating the finite actions. At the marked extension
require `ArithmeticFlag` for each corresponding flag. This compares the
ordinary terms on spanning tests and specifies the parameters of the
proper stable recursions. It uses the largest matching, so the individual
comparisons may have different witnesses.

`globalRow` uses the generator comparisons to transport each marked
entry. At the flag itself `flagRow` applies the measured tests using
the raw families, membership of the ambient and Levi cases at the
original and auxiliary groups, and the conjugacy measure criterion.
Together these give the two comparisons in `StableFlags` and hence the
row used by `classesOfGlobal`.

## Detecting a nonzero transfer vector

`positive` uses `GlobalOrders` to identify the extension coefficient
with the ratio of the two positive centre orders. `Matching.support`
follows an ordinary contribution through a matching. At a proper
branch the bijection carries the nonzero coefficient to an equal one
and the induction hypothesis carries the contribution at the successor.

For a given label and flag, suppose every marked entry with ordinary
support matches the marked entry of the flag. This holds in particular
when only that orbit has ordinary support. `matched` first transports
each contributing extension to the marked entry of its own class,
then uses the hypothesis there. Hence all contributing entries have
the same stable value. With the positive coefficients,
`vector_ne_of_matched` gives `vector_ne` whenever the stable flag value
is nonzero. This last criterion concerns labels in the selected blocks.
The extra comparison across supported classes is needed only for this
detection argument. The construction of `globalRow` compares entries
within each class.
