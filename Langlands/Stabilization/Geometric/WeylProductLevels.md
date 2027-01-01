# Linear product families in the Weyl comparison

Arthur's *A stable trace formula I*, §8, (8.1) uses ordinary transfer
on unramified classes. To compare the resulting product rows over Weyl
positions we need the same presentation in two calculations. At the
original places we evaluate the restricted test. At the added places
we track the generators on which the transfer vector is calculated.
This module derives their compatibility from `LeviProductLevels`,
`MeasuredAddedTransfers` and `UnipotentWeylGenerators`.

Fix a normalization `N` and fibres `J`. `ProductLevels` collects the
levels for the original Levi lists, raw test families, Levi membership
and the conjugacy measure input. For each product position `z`, `lift`
selects a lift from the original list. At its Levi, `Measures.independent`
uses the raw families and membership to obtain independence of the
restricted ordinary orbital integrals. With this proof the lift supplies
linear `rows` and corresponding `pairs`. Their zero test fixes `prod`.

`generators` transports the pairs to that presentation along the
equality between the Levi and ambient place sets. `source` proves
that every stable index at this position uses the same source tests.
`realizes` transports the calculation of a specified transfer vector
under a class equivalence, assuming `HasRow` for the lift.

`Changes` requires common presentations for each product and flag
comparison and visibility compatibility for products. `pullbacks`
assembles these changes with `prod`. The rows of `products` agree on
the zero test by definition. For any linear test selection, `atTest`
identifies evaluation with `ProductLift.test` applied to the actual
Levi restriction. If a nonzero row is realized in the sense of
`HasRow`, `extra` shows that its index belongs to the extra support on
every test, using constancy of that support and `ProductLift.extra`.
The common presentations, row identities and comparison of the
restricted tests still require separate inputs.
