# Correlations span the smooth compact tests of a finite cover

Let $G$ be a second countable locally compact Hausdorff real Lie group with a finite-dimensional vector space model. Suppose there is a surjective homomorphism $q:G\to A^\times$ with finite kernel which is a local homeomorphism, where $A$ is a finite-dimensional real Banach algebra. Let $\mu$ be an inversion-invariant Haar measure on the Borel sets of $G$.

`KPArchCorrelationSpanStatement` says that every smooth compactly supported complex function on $G$ is a **finite complex linear combination** of the functions
$$
 x\longmapsto\int_G \overline{s(y)}s(yx)\,d\mu(y),\qquad s\in C_c^\infty(G,\mathbf C).
$$
These are `kpManifoldCorrelation` in the notation of `KPArchTestSquareStatement`. No projection to a central character is made.

This internal variant of the factorization in `Langlands.Representation.Archimedean.DixmierMalliavin` is motivated by extending linear identities known on squared integrated actions to arbitrary tests on the pure archimedean subgroup. Localizing the support allows use of the factorization on the unit group, with the first convolution factor close to the identity. Polarization then gives the correlation span. The statement assumes only a local homeomorphism for the homomorphism because smoothness can be detected by the locally injective matrix representation as in `KPArchMatrixChartStatement`.
