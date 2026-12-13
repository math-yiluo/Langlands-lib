# Opposite real quarter turns on an adelic flat family

`KPRealQuarterTurnFlatInverseStatement` concerns an adjacent root \((i,j)\) and a real place, with lifted rotation, root and positive coroot curves \(k,x,a\) satisfying the positive cotangent chart. Assume the covering, primitive-root, kernel-exponent and root-character hypotheses of `kpRealQuarterTurnContinuation`. Let \(F_\eta\) be the flat family of a continuous, archimedean-smooth function \(f\) satisfying the stated induced laws for all parameters. At every \(g\) with orthogonal component at the place, assume `KPRealAngleAmplitude` for \(t\mapsto f(k(t)g)\) with the parity of the real character data \(d\).

Write \(H_\eta\) for the Borel Iwasawa height character pulled back to the cover, and \(z(\eta)=n(\eta_i-\eta_j)\). There is a selected local continuation \(N\) for the integral of
\[
 F_\eta(k(\pi/2)x(t)g)
\]
against real volume with the denominator for \(d\). Suppose \(-1<\Re(d.\mathrm{exponent}+z(\nu))<1\) and \(\nu'_i=\nu_j,\ \nu'_j=\nu_i\). Form the family
\[
 G_\eta(g)=H_\eta(g) H_{\nu'}(g)^{-1} N_\nu(g).
\]
The opposite integral with \(k(\pi/2)^{-1}\) and input \(G_\eta\) has a selected local continuation \(N'\) for the inverse character data, with \(N'_{\nu'}(g)=nF_\nu(g)\) at every adelic argument. The two continuations use their respective open simple-root half-spaces as specified by `IsKPSelectedLocalContinuation`.

## Proof

`kpRealQuarterTurnFlatInverse` obtains the forward continuation from `kpRealQuarterTurnContinuation`. The block root lift agrees with the canonical upper splitting in the covered factor. The induced law gives upper invariance, and `kpRealAngleCovariance` gives the positive coroot action. The ratio of height characters is unipotent invariant. Its coroot action follows from `borelHeightCharacter_unitIdele_coroot` using multiplicity one at the real place. Consequently `kpRealQuarterTurnRootLaws` gives the inverse root laws for \(G\).

The negative chart follows from `kpRealOppositeAngleChart`. At an orthogonal base point every rotation preserves the height, so the two scalar functions in `kpRealQuarterTurnInverse` are the height and the height ratio there. To reach any argument, `flatDecompose` removes a lifted positive diagonal followed by a lifted unipotent. It takes the diagonal as an \(n\)-th power using the exponential of each logarithmic Iwasawa coordinate divided by \(n\). Thus the lift belongs to the power center preimage, and the induced law supplies its entire multiplier. The height ratio on the permuted diagonal has an entire multiplier equal to one at \(\nu'\). Applying `kpRealQuarterTurnTransport` gives the affine substitution and Jacobian identity required by `kpRealQuarterTurnInverse`. This proves the claimed formula without imposing a compactness condition on the final argument.
