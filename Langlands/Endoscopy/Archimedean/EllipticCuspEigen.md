# Elliptic traces of cuspidal eigenfunctionals

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.1, pp. 456–457, construct the elliptic spectral transfer by restriction to cuspidal tests. IV.2.1–2, pp. 443–444, give the central compatibilities and the description by elliptic coordinates. `EllipticCuspEigenStatement` isolates the case of a single joint eigenfunctional, as needed for the individual coefficients in IV.3.4, p. 463.

Take an inner type real reductive group, a twisted space, a character, Haar measure, the parabolic and twist data and a set of normalizer lifts as in `EllipticTrace.Coordinates`. Use such coordinates $F$ on the span of the elliptic traces, with the central character of each basis vector specified by its label. Here and below this means the character of the center of the enveloping algebra.

`EllipticTrace.CuspTransform` assumes a subspace $U$ of the smooth compactly supported twisted tests, a surjective complex linear transform $p$ from $U$ to the uniform Paley–Wiener space of $F$, and finite sublevels of the basis sizes. The zero values $p(f)_k(0)$ must equal the actual pairing of the basis vector $b_k$ with $f$. The subspace is stable under a specified central action $D$ given by the central differential operators in each orbit chart. The conditions describe the input needed from a cuspidal transform. They do not characterize cuspidality of $U$.

Restriction of the paired vectors to $U$ is injective. Let $L$ be a continuous linear functional on the Paley–Wiener space. Assume that each real split translate of $p(f)$ lifts to a test in $U$ on which $L\circ p$ has the same value (`SplitFixed`). Assume also
$$
 L(p(D_z f))=\psi(z)L(p(f))
$$
for a character $\psi$ of the enveloping center. Then a unique vector $x$ pairs with $f$ as $L(p(f))$ on $U$. Its pairing on the full test space lies in the span of traces of elliptic realizations with common infinitesimal character $\psi$. The action `F.act` on $x$ is scalar by $\psi$, and every nonzero basis coefficient of $x$ has that character. In particular this gives zero when the block is absent. Equality with the original functional is asserted on $U$ only.
