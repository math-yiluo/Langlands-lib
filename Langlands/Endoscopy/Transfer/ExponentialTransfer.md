# Ordinary transfer near the identity

`Exponential.ExponentialTransferStatement` is a local reduction over a
nonarchimedean field of characteristic zero. It takes the test and orbital
transport of `ExponentialOrbitalStatement` and normalized
`LieTrace.OrdinaryTransfer` to `Transfer.Descent.AtIdentity` for one ordinary
group datum. The geometric comparison and the Lie transfer result are inputs.

## Comparing the rows

For every ambient-regular row in a neighborhood of the auxiliary identity,
`Row` gives a Lie row whose exponential equals the projection. It identifies
the rational classes of the matching Lie fibre and the stable Lie class with
the chosen transversals for group matching and stable summation. The source
uses the full centralizer and trivial twisting character. The target uses
the neutral subgroup downstairs, assumed to coincide with the full rational
centralizer. Each pair of representatives uses the same quotient measure.
The upstairs stable representatives lie in the specified `Lift`. The Lie
discriminant factors are nonzero and constant on the target transversal with
the value at the Lie row.

Write $d(X)=|D(X)|^{1/2}$ for `Weighted.lieDiscriminantFactor` on either
Lie algebra. Since `LieKernel.Kernel.J` already includes this factor, the
coefficient for raw Lie integrals is
$$
b(Y,X)=\Delta(Y,X)d(X)/d(Y).
$$
The corresponding group coefficient $a$ is `Transfer.rawFactor`, including
the twist multiplier. `Neighborhood.Relative` asks for $a_i b_j=a_j b_i$
for any two entries in the neighborhood, even in different rows. It requires
no reference pair when there are no entries.

This is the test-function implication obtained by combining the two
normalizations with exponential transport. It does not construct the
geometric neighborhood or identify the relative factors for a given
endoscopic datum. `Descent.AtIdentity` is the local input for centralizers
in `Transfer.SemisimpleDescent`.
