# Orthogonal coordinates on the character space

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, pp. 428–429 and IV.3.4, pp. 461 and 463, use the decomposition of elliptic distributions by infinitesimal character. To control the terms in an elliptic transfer expansion one needs the center action in the basis used for Paley–Wiener coordinates. `EllipticTraceCoordinatesStatement` identifies this action and supplies the parameter equation used by `InfinitesimalBlocks`.

Fix inner type, a parabolic pair $P_0$, a real Lie algebra automorphism $A$, a Haar measure and a set of normalizer lifts $S$. Only actual `EllipticRealization` models enter the trace space, so $P_0$ is minimal whenever a model occurs. `EllipticTrace.Label` consists of all ordinary infinitesimal characters $\chi$ with a nonzero trace block $E_\chi$ in this space.

`EllipticTrace.Coordinates` assumes the inner product data `PW.Blocks` indexed by these labels, including finite dimensions with a uniform bound, and an orthogonal basis with finitely many lengths as in `PW.Blocks.Coordinates`. It assumes a linear pairing $J$ with twisted tests that identifies the distribution space with the span of the actual traces. For each basis vector $b_k$ of label $\chi_k$ the only compatibility with the trace decomposition required is $J(b_k)\in E_{\chi_k}$.

The statement gives the exact image $J(V_\chi)=E_\chi$ for every coordinate subspace. For central $z$, define `act` by $b_k\mapsto \chi_k(z)b_k$. This acts by $\chi(z)$ throughout $V_\chi$ and is the unique linear map $L$ satisfying
$$
 J(Lx)(f) = J(x)(D(z)f)
$$
for every $x,f$, where $D$ acts by left differentiation on the tests.

The last conclusion holds independently of the coordinate assumptions. Suppose the twisted space is topological, $A$ is the differential at a twisted point and $\eta$ is a central form giving the derivative of the twisting character along each exponential curve. On a split Cartan $H$, take a representative $T$ of the resulting center automorphism. Every nonzero trace block has a parameter $\Lambda$ such that $\Lambda\circ T$ and $\Lambda+\eta|_H$ parameterize the same character. This is `EllipticTrace.Compatible` for the labels above.

Given a `SpectralCartan` on which $T$ realizes the designated cocharacter action, `Coordinates.toBlocks` uses these conclusions to form `InfinitesimalBlocks` with the original pairing space, coordinates and central action. The construction leaves the choice of the inner product, basis, cocharacter realization and bounds on the block dimensions as inputs.
