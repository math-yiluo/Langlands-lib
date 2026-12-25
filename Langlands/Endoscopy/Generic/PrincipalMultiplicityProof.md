# Extracting multiplicities by principal transfer

`principalMultiplicity` uses `germDilation` to produce an expansion on
scaled tests. Two transports of a fixed test through the same chart agree
on the target by the inverse chart, and both vanish off the target. For
each Lie algebra test this identifies the constructed group tests with
the supplied ones eventually, giving `Expands` on the supplied chart.

`regularLimit` with every weight equal to one gives the limit of the
sum of the characters with coefficients \(b_j=\sum_i c_i(j)\). For an
outer average, `outerExpansion` gives this same limit on the projected
chart because the regular terms and coefficients are unchanged.
`orbitalSeparation` gives linear independence of the connected regular
distributions after Fourier transform.

Apply `principalRegular` to this sum, using the realization on matching
tests and ECR1. The twisted norm hypothesis implies \(|b_j|=1\) for
every \(j\). At each orbit with compatible Whittaker lattices,
`packetMultiplicity` converts this norm into individual multiplicity
bounds, the coefficient formula and uniqueness of the generic index.
