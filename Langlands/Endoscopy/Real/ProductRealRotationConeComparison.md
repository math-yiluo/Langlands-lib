# The pairing from a cone witness in the model chart

In degree $2(m+1)$ with $m>0$, fix a rotation model with complex chart $E$ of signs $z$. Assume there is an oriented class whose support passes `InRotationCone hn ρ E`. This tests the differential of a supporting exponent in the model chart. `Frame.conePairing` takes the signs of a class satisfying this test as the origin for `supportPairingAt`. It uses a block decomposition and existence of an ordered presentation. The definition requires no second chart.

The results use the hypotheses of `exists_inRotationCone_iff`. In particular, the real points are connected, the compact Cartan subgroup is preconnected, the system is positive, the frame forms are independent and the measure is Haar on the norm-one group. The matching discrete data have an oriented chamber placement and the least weight is zero. The square root $\rho$ of the form parameter has conjugate $-\rho$ for even $m$ and $\rho$ for odd $m$.

## Origin and trivial row

The witness gives the signature equality for the alternating signs and the cone condition for their signed orbit by `exists_inRotationCone_iff`. The first part gives a stably related alternating chart by `realEllipticStable.range`. The second gives `ConeReference` for **every** chart with alternating signs by `specialOrbit_differential_eq`.

By `InRotationCone.signs`, the signs of the chosen class are alternating. Thus `conePairing_eq` identifies the pairing with `supportPairingAt` based at those signs. `conePairing_one_iff` combines `supportPairingAt_one_iff_cone` with `inRotationCone_iff_chart` to show that a row is trivial precisely when its class passes the test in $E$. The injectivity of `supportSigns` gives `unique_inRotationCone`, so exactly one class does so.

## Ordinary comparison

Fix a presentation $S$ for the unpermuted exponent, a packet projection $Q$, a dual centralizer element $y$ and the two restricted trace models of `supportPairingAt_ordinary_iff`. Then `conePairing_ordinary_iff` characterizes the full complex coefficient function of this column. It is the evaluation of `conePairing` at the image of $y$ under `specialEquiv` and $Q.p₀$ if and only if the weighted character equals the ambient numerator sign times `ordinarySum` for all the following choices together.

* Take any alternating complex chart stably related to $E$ and any family of permutations matching the chamber signs of $S^{-1}_E(y)$ to their assignments.
* Take every strong rotation with an invariant based at that chart and every corresponding lift in the model chart.

For necessity of the coefficient formula, specialize to the chart just constructed and a family from `exists_matching_permutations`, then apply `supportPairingAt_ordinary_iff`. Conversely the same theorem applies to every allowed chart and family since every such chart is a cone reference. Both directions use `conePairing_eq`.

This derives the comparison from the support and ordinary trace results. Existence of a class passing the test and the two smaller trace models remain assumptions. Identifying the cone test with Whittaker genericity requires further representation theory.
