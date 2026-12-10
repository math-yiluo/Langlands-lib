# Pointwise evaluation of normalized real cotangent jets

`KPRealCotangentJetNormalizationStatement` gives an operator holomorphic in
operator norm for `Re s > -1`. On a nested jet with more than one angular
derivative, its value at each right point agrees for `Re s > 0` with the
cotangent integral of the scalar angular profile multiplied by the
reciprocal real gamma factor. For odd parity the angular values at zero and
π must sum to zero at each right point.

The proof applies `kpRealRankOneJetNormalization_spec` to jets valued in the
space of right-variable jets. Point evaluations separate those jets, so the
scalar endpoint identities give the endpoint identity in the jet space.
On the convergence half-plane, the continuous point-evaluation map
commutes with the Bochner integral.

This is the right-variable form of the rank-one real pole cancellation in
the proof of Proposition I.6.1 of Kazhdan–Patterson, *Metaplectic forms*
(1984), printed pp. 101–102.
