# Calibration of the arithmetic pinning

The unramified calculation in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates evaluating the inverse pairing at an integral reference. This module gives two sufficient criteria for a pinned relative constant on the covering Levi to equal one. The classes used are the continuous Galois classes of the restricted words.

`periods` restricts the given absolute period chart to the reference action. `Lengths` asks that each of the four sections have inversion length. On the reference action there are no inversions, so the four normalizer words are trivial. `IntegralReference` combines these tests with phase coordinates, identity evaluation at the distinguished period, an integral subgroup chart and lift, the dual inertia tests and dual weights. Its `scalar` theorem applies the integral representative calculation to these exact periods and words. Taking the inverse gives `relative`.

`Calibration` compares two pinnings over the same local field. Their Weil groups are identified through their projections, giving equality of the actions on coefficient units. The inputs are phase coordinates with the same evaluation on the distinguished period, a lattice map, geometric and dual based maps in opposite directions, and the indicated weights. The change of scalar coordinates identifies all periods because the distinguished period generates the scalar kernel. This yields a common period chart for the two frames. Their transport over the Galois group preserves the arithmetic scalar, and hence the relative constant. `normalized` only needs an integral reference on the second pinning.

The assertions are conditional on the arithmetic pinning and the indicated integral or comparison data. They do not give existence of those data on all matchings.
