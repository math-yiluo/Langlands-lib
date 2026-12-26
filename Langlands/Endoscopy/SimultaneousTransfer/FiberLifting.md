# Supported lifting on regular fibers

This module derives a regular part of the local gluing argument for Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.11(i) and I.4.12 pp. 95–101. Work over a nonarchimedean local field of characteristic zero with a common parameter chart. The target is a tuple of stable quotient classes. Its `rowSupport` consists of parameters with a nonzero evaluation on at least one strong matching row.

## The boundary of the support

Assume the parameter space is Hausdorff. For each target datum, `StableSpace.compact_active` supplies a compact set of projected points meeting all nonzero stable evaluations. The chart is constant on the relevant orbits. The finite union of the images of these compact sets is closed and contains the row support. This proves `compact_closure_rowSupport`.

At a parameter satisfying `strongLifts`, every downstairs point of every target fiber lifts to a strong row. If all rows at that parameter vanish, each lift witnesses vanishing for its projected point. `StableSpace.zero_near` gives vanishing in a neighborhood for each datum. Intersecting finitely many neighborhoods excludes the parameter from the closure of the row support. Thus `compact_rowSupport` needs the lift condition only on that closure. This condition may fail at singular parameters.

## Interpolation with two support restrictions

Assume also zero-dimensionality, the row laws, compatibility, and existence of the top transfers. Let the tuple be fixed under the top symmetries and have compact row support. For each contributing parameter supply a `RegularFiber` with the representatives of its block in a prescribed open set \(U\) of the source. Let \(V\) be any open neighborhood of the row support in the parameter space.

`fiberLift` prescribes the finitely many block values by orbital interpolation in \(U\). The transfer of this test is fixed, so `RegularFiber.agree` extends agreement with the desired tuple to all rows in a neighborhood. Shrink to a clopen set inside that neighborhood and \(V\), then cut the test by its inverse image on the source. `row_pull` keeps the agreement there. Off the compact row support use the zero test. `glueEvaluations` combines these local solutions inside the submodule of tests supported in \(U\cap C_{\rm source}^{-1}(V)\). Determination by the strong rows gives equality of stable quotient classes.

`fiberLift_cuspidal` takes the union of the open domains of the chosen fibers for \(U\). It avoids every rational ambient conjugate of a regular proper Levi row. The resulting test vanishes pointwise there, and `RegularRegion.of_regular` gives cuspidality of its quotient class. This result uses the strong lift condition on the closure and the regular fiber data on the contributing parameters. It provides no singular descent and assumes existence of the top transfers.
