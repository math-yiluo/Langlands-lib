# The coefficient on a section of the elliptic triples

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.3, p. 392, chooses representatives of the isomorphism classes of elliptic endoscopic triples. In §9.4 on p. 393 the coefficient is

$$\iota(G,H)=\tau_1(G)\tau_1(H)^{-1}
\big|\operatorname{Aut}(H,s,\eta)/H_{\rm ad}(F)\big|^{-1}.$$

`TripleSection` uses `EllipticTriple.Equivalent` to specify one representative per class. For each representative `TripleCoefficient` uses the [coefficient dictionary](../Coefficient/Global.md) at the actual matrix datum, with $W=\Gamma_F$ and the identity Galois projection. This fixes the actions used to compute both relative Tamagawa factors. The matrix quotient `A.D.Out` is the dual model of the automorphism quotient as in [EllipticTriple](EllipticTriple.md).

`RegularCoefficientStatement` asserts existence of these sections and centre coordinates for a dual model of the quasi-split reference group. For every such choice of coordinates, it identifies the dictionary factors with `groupTau` for $G$ and $H$, asserts their positivity, and gives the displayed formula for `Coefficient.kottwitzCoefficient`. The comparison uses the dual centres computed at maximal tori, including independence under the inner identification of $G$ with its quasi-split form. The cohomology in the factors is that of `Coefficient.kerOne`, with the discrete topology on the dual coefficients.
