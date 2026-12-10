# Leading coefficients on rays of a parabolic chamber

For normalized induction from Langlands data \((P,\sigma,\nu)\), consider the
matrix coefficient of \(\exp(tH)m\) between Harish–Chandra vectors \(x\) and
\(y\), with \(H\) strictly positive on the roots of \(P\) and \(m\) in the
zero Levi subgroup. `InducedLeadingCoefficientsStatement` identifies its limit
after multiplication by \(\exp((\rho_P-\nu)(tH))\). Given the scalar opposite
intertwiner and ray limit, the result is the inducing coefficient
\(\langle z(y),\sigma(m)b(x)\rangle\), with the inner product linear in its
second argument. Some \(x\) has \(b(x)\ne 0\). For any nonzero \(y\), some
compact translate has nonzero \(z\).

This is the limit pairing in Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition (2000),
IV.4.4(1), together with the compact translations in the proof of IV.4.5.

The proof `inducedLeadingCoefficients` chooses smooth section representatives.
It defines \(z(y)\) by evaluation at the identity and \(b(x)\) by the same
evaluation in the opposite intertwiner image. Compact restriction determines
a smooth section, and translation moves a nonzero compact value to the
identity. The scalar opposite formula applies because evaluation of a
Harish–Chandra section at the identity is compact-finite for the Levi. The
opposite section's covariance at \(m^{-1}\) gives \(\sigma(m)b(x)\) in the
limit pairing.
