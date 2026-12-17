# From positive finite tests to one ordinary term

`kpOrdinaryPacketDetection` proves `KPOrdinaryPacketDetectionStatement` under its stated residual and trace hypotheses.

Apply `kpOrdinaryDiscreteExpansion` to the given orthogonal decomposition. Its outside spherical indices and eigenvalue pairs work simultaneously for every operator in the hypothesis. Restrict those indices to the fibre with the specified traces and determinants.

`exists_integral_product_test` gives finite tests with nonnegative integral character products and a nonzero value at the distinguished index. Project each test to the anti-genuine part. All character values are unchanged by `distribution_antiGenuineProjection` because of the prescribed scalar actions. Set the coefficients to zero at all other labels. `kpDiscreteWordDetection` gives a manifold test at which the real part of the sum on the ordinary fibre is positive. In particular the fibre is nonempty.

`kpOrdinaryPacketMultiplicity` uses the local residual assumption and makes this fibre a subsingleton. The selected subspace therefore has the full positive weight. Equality of traces and determinants gives equality of the Euler polynomials and then of the unordered eigenvalues by `Eigenvalues.eulerPolynomial_injective`. This identifies the spherical action and transports the isobaric parameters to the reference family. The attached spectral system gives `KPCommonLinearSpectrum` on a singleton.

Finally suppose the selected compression weights factor as in the statement. At every label and test the constant map from the singleton to the selected ordinary index identifies the matching fibre on the support, including when the weight vanishes. Apply `kpSignedPacketMoment` to that map and the cover injection. Substitution gives signed Hecke moments for the two families of manifold traces, with the phase on the ordinary term. Realize the traces simultaneously on the disjoint union of index types and apply `kpDiscreteManifoldMomentReduction` to obtain the square comparison.
