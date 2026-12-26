# Finite-level duality for the idèle-class tensor cokernel

The module `Langlands.Stabilization.Elliptic.TorusShaFinite` assembles the duality at a finite
Galois level. For a finite Galois subextension $K$ of $\bar F/F$ with group $G$ and a
representation $X$ of $G$, `Cokernel K X` is $(C_K \otimes X)^G$ modulo the image of
$(J_K \otimes X)^G$.

`cokernelHomologyEquiv`, assuming `RealFundamentalClassStatement`, identifies `Cokernel K X`, for
$X$ finite free, with $H_1(G, X)$ modulo the corestrictions from the decomposition subgroups of the
standard embedding: it is `TorusShaImage.cokernelEquiv` with the places of
[TorusShaPlaces](TorusShaPlaces.md).

`cokernelCharEquiv` is the finite-level duality. For a representation $\rho$ of
$\operatorname{Gal}(\bar F/F)$ on $M$ with open kernel and an additive bijection $e : X \simeq M$
intertwining the action of $G$ with $\rho$ through restriction to $K$, `Cokernel K X` is in
bijection with the complex characters of `Coefficient.kerOne ρ hρ`. The bijection composes
`cokernelHomologyEquiv`, the Pontryagin duality `TorusShaPairing.homologyPairing` (the quotient is
finite by `TorusShaPairing.finite_H1`) and the identification `KerOneFiniteLevel.kerOneEquiv` of
`kerOne` with the classes trivial on the decomposition subgroups.
