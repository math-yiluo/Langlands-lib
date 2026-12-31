# The matching fiber of a signed source point

Let $G,H$ be affine group schemes over a characteristic zero field $F$, with automorphisms $\alpha,\beta$, and let $N$ be [norm data](../SimultaneousTransfer/GeometricNorm.md) from the first pair to the second. Let $E/F$ be finite with an $F$-automorphism $\sigma$ squaring to the identity. Fix a group isomorphism $\rho:\mathrm{GL}_n(E)\to G(F)$.

`SignedNormCoordinates` is the following compatibility hypothesis on the source. Write $K=\overline F$ and $A=K\otimes_F M_n(E)$. There must exist a group isomorphism $\kappa:A^\times\to G_K(K)$ taking $1\otimes x$ to the base change of $\rho(x)$. Under this isomorphism $u\mapsto\alpha_K(u)^{-1}$ on points must agree with the scalar extension of `signedAdjoint` on units. This condition involves the source and its twist alone.

Write $\theta$ for `glTwist` and $P_x$ for the characteristic polynomial of $x\theta(x)$ over $E$. Suppose $\delta\in H(F)$ matches $\rho(x)$ under `NormData.Related`, and $P_x$ is separable. Under the coordinate hypothesis, `SignedNormChartStatement` says that $\delta$ matches $\rho(y)$ if and only if $P_y=P_x$.

This is an internal support criterion for the signed orbital sum. The geometric source class is unique by `SimultaneousTransfer.normClass`, using the Weyl compatibility in the norm data. The criterion of `SignedGeometricNormStatement` identifies the rational points of that geometric class by the polynomial, and the defining two conjugacy equations of the norm chart preserve matching throughout the class. Constructing the compatible coordinates and finding the initial match are separate problems. The rational twisted conjugacy classes within the fiber can be distinct.
