# Approximating the unit on a cuspidal lift fibre

`KPApproximateTransferredComparisonStatement` is an internal sufficient condition for `KPInvariantSpectralExpansionStatement`. It combines genuine block comparison with a variant of the mixed trace comparison tailored to `KPFibreTraceApproximation`. The module proves the implication and leaves the sufficient condition as a proposition.

For a finite nonzero invariant measure and all sufficiently large sets of finite places, fix the outside uniformizers, local splittings, Haar measures and orthogonal decomposition of the discrete part as in the statement. For each spherical cuspidal index separately, choose real labels on the linear and covering sides. The covering labels must satisfy `TraceCentralLabels`. At each label and for each anti-genuine finite test with a matching linear test and measure ratios, require the pair of units to lie in the pointwise closure of the following pairs.

* The first coordinate is a function on the outside lift fibre. It agrees at the chosen label with covering infinite trace factors evaluated at one smooth compact kernel, and has nonnegative real part there. The trace factorizations are required on the whole fibre.
* The second coordinate is a scalar. When the chosen index has this label, the scalar equals its infinite trace at a second smooth compact kernel.
* The two kernels and the finite tests must satisfy `KPMixedBlockIdentity` for the restricted traces with the indicated orbital scale.

## Proof of the implication

`KPApproximateTransferredComparisonStatement.separate` chooses admissible irreducible finite components on the fibre and verifies genuineness. For a finite test, `kpLinearOrbitalWeight` supplies matching data. For each approximating pair, atomicity removes the diffuse terms. Genuine block induction handles the proper terms, and `compare_orbital` and `extend` give the signed word comparison. Its fibre identity, together with trace factorization, gives the weighted sum required in `KPFibreTraceApproximation`. Nonnegative real parts preserve positivity when all finite character products are natural numbers. The same argument works both with the actual linear finite character product and with the product from any given admissible lifts, by the matched weight identity.

An auxiliary anti-genuine integral test from `integral_product` detects every summand contributing to the original finite test. `hasSum_of_dominated` thus removes the multipliers and gives summability and the prescribed sums. Isotypic uniqueness makes the finite characters independent of the chosen components. Finally `kpInvariantSpectralExpansion_of_approximateTransferredComparison` uses the separate character comparison to assemble the two simultaneous expansions.
