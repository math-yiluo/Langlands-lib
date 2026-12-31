# Finite spectral expansions uniform in the twist

`TwistedSpectralCoefficientsStatement` extracts the coefficient calculation behind Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.3–4, pp. 460–463, especially the finite sum on p. 463. It uses the abstract transfer of `EllipticCenterTransfer` and the entire twist families of `TwistedTransferRows`.

For an auxiliary parameter of dimension $m$, a `TwistCoordinate` consists of a source Levi, an index of its elliptic basis, and an entire map $p$ to the source twist space. The flexibility to use general entire maps includes the linear identifications of twist parameters. For a transform $\Phi$ to the product of Levi Paley–Wiener spaces, `Expansion` requires

$$F(z,f)=\sum_{y\in\operatorname{supp} k} k_y (\Phi f)_{a_y,i_y}(p_y(z))$$

for every complex $z$ and every test $f$. The finitely supported coefficient function $k$ is independent of both. Each nonzero summand's basis index must have the prescribed ambient spectral type $q$. The empty sum is allowed.

The first assertion gives entireness on each test and membership at every twist in the span of traces at joint eigendistributions of type $q$. Indeed each basis vector is such an eigenvector and each Paley–Wiener coordinate is entire.

The second assertion gives this expansion for every member of `InfinitesimalBlocks.twistSpan` when the labels satisfy the shifted orbit comparison `Labels`. For each generating row, the transferred elliptic vector has a finite basis expansion. The support assertion of `EllipticCenterTransferStatement` puts its indices over $q$. Using the same parameter map on all those indices and taking finite linear combinations gives the formula. The statement assumes the central transfer data in the definition of the span. It makes no assertion that a given stable character on matching tests lies in that span.
