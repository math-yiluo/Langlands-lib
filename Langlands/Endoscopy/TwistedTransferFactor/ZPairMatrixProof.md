# Proof of the matrix z-pair construction

`Langlands.Endoscopy.TwistedTransferFactor.zPairMatrix` proves `ZPairMatrixStatement` by constructing the splitting-field homomorphism needed for `zPairInduction`. Write $p$ for the projection of the endoscopic extension to $W$ and $K=\ker p$.

## Matrix coordinates

If $x\in P$ projects to the identity, its conjugation on $K$ is trivial. Indeed the specified action of $x$ after the dual inclusion is conjugation by $s(1)=1$, and the inclusion is injective. Therefore $x$ is in the image of the old centre $b$.

For $x\in P$ with $\sigma(p(x))=1$, multiply $x$ by $(1,p(x))^{-1}$ in the ambient L-group. The product has the same matrix coordinate as $x$ and trivial Weil coordinate, so the matrix belongs to the ambient dual group. It centralizes the ambient torus by the splitting hypothesis and hence belongs to that torus by self-centralization. Inverting the torus embedding on its range gives a homomorphism $f$ from this subgroup of $P$ to $D(M)$. Its continuity follows from the embedding and continuity of the matrix coordinate.

## Compatibility and lifting

The restriction map $M\to\pi_1(H)$ is surjective. Apply `zCentreLattice` to extend the dual centre map to $D(M)\to D(\pi_1(H_1))$. Composing with $f$ gives $\rho$. For $x\in P\cap K$, write $x=b(\chi)$. The prescribed matrix realization of $b$ and injectivity of the torus embedding identify $f(x)$ with the pullback of $\chi$. The composition identity from the lattice lift and compatibility of the two centres now give $j(\rho(x))=i(x)$.

The section in the endoscopic datum takes values in its subgroup, giving a continuous homomorphic section of $p$. The image of the new centre lies in the target kernel and centralizes the old group. With these facts, `zPairInduction` supplies the homomorphism under the stated cohomology hypothesis. Independently, `zPairMap` proves the closed embedding assertion for every homomorphism satisfying the z-pair conditions.
