# Varying the source of the unnormalized integral

The comparison in AGIKMS, Theorem 6.5.1, uses mixed twists on a fixed Levi. To enlarge the system of parabolics beyond the displayed arrows, the new entries have to use these same twists.

`FlagCompact.IsOrderMap j δ H` requires that at every point of the image of \(j\), the vector \(H\) records the valuations of the characters \(δ\) at some preimage in the rational points of the Levi. Each rational presentation gives such a vector by `isOrderMap`. Conversely `IsOrderMap.eq` applies injectivity of the Levi point homeomorphism to identify the preimage with its inverse image in the chosen presentation. Thus any presentation computes the prescribed vector.

For an admissible finite-length inducing representation, `pairEntry` gives a meromorphic entry for any two presented parabolics with positive compact orbit mass. It assumes the common compact subgroup, diagonal nonzero character degrees and spanning of the axes up to finite index as in `FlagRationalEntry`. Write the given Levi embedding as the composite in the source presentation and use `IsOrderMap.eq` to identify the twists. Equality of the parabolic and radical point subgroups identifies the source decomposition. Apply `FlagCompact.entry` to the presented target. The function of two flags giving the orbit mass is only evaluated at this pair in `volumes`, so the constant mass used there gives the same measure.

`remaining` applies this to every missing non-diagonal pair when the entire set has rational presentations and every off-diagonal mass is positive. No agreement between the open convergence sets for different pairs is needed.
