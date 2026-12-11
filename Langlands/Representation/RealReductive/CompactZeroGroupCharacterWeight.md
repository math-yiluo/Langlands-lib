# Character integrability when the norm-one group is compact

The constant one function is a smooth compactly supported test function on a compact
norm-one group. `compactZeroGroupTestFunction` extends it with split covariance along
the product of the norm-one group and the split component. The integrability clause
of `IsRegularCharacterFunction` applied to this test gives `Integrable Θ μ`.

The split action on the nonzero Hilbert space implies continuity of the split
character. The spherical function is one on the compact norm-one group, so the
weight in `TemperedCharacterWeightIntegrableStatement` is one at exponent zero.
This proves the compact norm-one case of the character estimate discussed in
Wallach, *Real Reductive Groups I* (1988), §8.6.3, printed p. 322.
