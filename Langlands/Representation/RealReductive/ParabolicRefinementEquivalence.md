# The Hilbert-space equivalence for parabolic refinement

`ParabolicPair.refinementEquivalence` is the linear isometric equivalence
from normalized induction for the refinement of \(P\) by \(Q\) to
normalized induction first by \(Q\) and then by \(P\). The theorem
`refinementEquivalence_intertwines` identifies the ambient group actions.
This is the Hilbert-space equivalence of induction in stages in Knapp,
*Representation Theory of Semisimple Groups* (1986), Chapter VII, §2,
equation (7.5), p. 171.

The equivalence extends the currying isometry. On the compact picture,
a partition of unity approximates a continuous outer profile uniformly
by finite linear combinations of smooth inner vectors with continuous
coefficients. The corresponding jointly continuous sections on
\(K\times K_0\) satisfy the inner compact covariance in their second variable.

Normalized Haar averaging on \(K_0\) converts each approximating section
to a covariant direct profile on \(K\). The curry of this average equals
the average of the inner Hilbert-space vectors translated by \(K_0\).
The outer covariance fixes the target profile under this averaging, and
the uniform operator norm bound on \(K_0\) bounds the error. The
compact-picture \(L^2\) norm is bounded by the uniform norm, so the range
of currying contains the smooth outer vectors by closedness. Their
density gives surjectivity.
