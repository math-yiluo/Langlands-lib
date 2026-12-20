# Proof of the adjoint action identities

`OrbitTransport.measure` proves the change of variables used twice in [the adjoint comparison](PrincipalAdjoint.md). For the two stabilizers \(H,K\), membership in \(H\) corresponds to membership in \(K\) under \(\alpha\). This lets us descend the automorphism \(\alpha(g)=h c(g)h^{-1}\) to the two left quotients. The assumptions identify the pushforwards of the ambient Haar measure and the Haar measure on the source stabilizer with the specified target measures. By `isCompatible_map_equiv` the pushforward of the source quotient measure satisfies the quotient integral formula with the target group and stabilizer measures. Since the target stabilizer is closed, `IsCompatible.unique` identifies this pushforward with the target quotient measure. Right translation by \(h\) preserves that measure, so the composite on classes \([j]\mapsto[h c(j)]\) is measure preserving.

For the group row, change variables by this composite. The relation between representatives identifies the two conjugation integrands. Reindexing by the weight-preserving permutation proves invariance of the whole row. For the Lie terms the same substitution works because
\[
 E(j^{-1}\cdot x_r)=(h c(j))^{-1}\cdot x_{\sigma r}.
\]

For `principalAdjoint`, the pullbacks are by the forward maps \(E,c\). To compare Fourier transforms, `preservesVolume` first proves that \(E\) preserves additive Haar measure. The pairing identifies \(E\) conjugated to the dual space with the inverse of its dual map. Thus \((\det E)^2=1\), so the nonnegative Haar scaling character of its determinant is one by multiplicativity. The linear change of variables formula `map_linearEquiv_addHaar` therefore gives measure preservation. Changing variables by \(E\) in the Fourier integral shows that the Fourier operator commutes with pullback. This gives the desired permutation on the Fourier transforms.

Choose a neighborhood of the identity on which the inverse chart intertwines \(E\) and \(c\), and where both chart values are defined. Eventually the two group tests, after the appropriate pullback, have support there. On the neighborhood use the chart identities and linearity of \(E\) under square dilation. Off it both sides vanish.
