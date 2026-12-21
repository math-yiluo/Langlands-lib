# Radial product comparison up to a nonzero scalar

`ScaledRadialProduct` concerns a totally complex number field with compact additive adelic quotient. Fix the trace cover, a Haar measure on the complex general linear group and a finite set containing the places where the degree is not a unit. Prescribe components there, integral test pairs at two distinct members and a distinguished member for the regular support condition. Assume a cuspidal index spherical at infinity, outside the set and at the distinguished member, with realized twists at the other members. The ordinary radial powers are represented by smooth compact kernels and the initial infinite trace is nonzero.

Under these hypotheses the assertion gives a single nonzero complex factor and a `ScaledProductComparison` for the model weights of the index. The same natural multiplicities and covering terms work for every allowed tuple. The factor may depend on the prescribed data.

## Proof

`exists_productCharacters` erases the distinguished member from the finite set. At the remaining places `RealizedTwist` supplies the representations, scalar actions and triviality on roots of unity. Applying `exists_sourceCharacters` to this smaller set uses sphericity at the erased member.

`scaledRadialProduct` proves the assertion for rank $r+1$ with $r>0$. It takes the invariant quotient measure and a Haar measure projecting to the ordinary measure. It realizes the two compatible characters by restricted tensors and chooses the outside corrections and positive `ProductScalings`. The latter give the tensors for every tuple and odd power. `radialPowers` and `radialCoverPowers` supply the two positive power scales. The initial nonzero trace ensures the ordinary operator is nonzero.

The ordinary and corrected covering weight formulas supply nonzero trace multipliers. Choose an orthogonal decomposition of the discrete part, Haar measures at the remaining places and local uniformizers. With `kpSphericalOrbitalTransfer`, the corrected compression theorem now applies. `ProductCompressions.scaled` yields the required comparison with the ratio of the covering trace multiplier times its power scale to the ordinary trace multiplier times its power scale. Neither a value of one nor integrality of this ratio follows from this result alone.
