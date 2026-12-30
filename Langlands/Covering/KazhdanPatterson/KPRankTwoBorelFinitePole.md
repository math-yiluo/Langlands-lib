# Local convergence of the crossed Weyl terms

`borelPoleLocal_leftFinite` extends the argument of `borelPoleLocal` to two left-finite tests. For either order of opposite Weyl signs the Gram coefficients along the diagonal are absolutely summable at the origin and satisfy the local difference estimate of `PoleLocal`.

The proof first restricts the index set to determinant types by `borelWeyl_support`. For these types `exists_borelTwists` gives parabolic covariance, and the empty rank-two index admits a `CompactDeterminantLift`. Continuity of the inducing vectors follows from adelic smoothness. Applying `convolution_span_leftFinite` to this family supplies the finite span required by `exists_convolutionCoordinates`. This gives a sampled expansion with a single sampling matrix for each test.

The restrictions of the Hilbert basis to the determinant indices remain orthonormal. Their local Bessel estimate allows `SampledTwistExpansion.weylVector_squareLocal` to be applied separately to each test. The inner product identity for the Weyl Gram coefficient then gives the stated convergence by the vector square bounds.
