# The ordinary comparison character on the auxiliary group

`ZPairCharacterStatement` isolates the ordinary character in the comparison
of Kaletha, *Covers of reductive groups and functoriality*,
arXiv:2209.14357v2, Proposition 4.5.1 and Remark 4.5.2, pp. 65–67.
This is a consequence of the cochain calculation on p. 67 in the presence
of a classical splitting. The statement concerns the character on
$H_1(F)$ obtained by removing the contribution of that splitting from
the auxiliary correction. The genuine character of the fibre product
also needs the genuine factor from the cover of $H(F)$.

Take the dual realization of a z-pair, with closed target dual group,
Galois action on its centre and a continuous homomorphic section $s$ of
the endoscopic extension inducing the prescribed action on the dual
kernel. Write $s_1$ for the section of the target L-group. There is a
unique continuous ordinary cocycle $z$ in $Z(\widehat H_1)$ satisfying
$$
\xi(s(w))=z(w)^{-1}s_1(w).
$$
For any twisted section $e$ with $s=u_0 e$ and
$\xi(e)=u_1^{-1}s_1$, where $u_0,u_1$ are parameter cochains for the
old label and its image, this gives $z=u_1/\widehat p(u_0)$.
Here $\widehat p$ is the induced map of dual centres. This formula
compares all such presentations of the same $s$.

Assume `TransferFactor.Toral.IsTorusCorrespondence`, with the pairing,
naturality and orbit conditions restricted to actual tori.
Then $z$ defines a unique character
$\nu$ of $H_1(F)$ by torus presentation. For **every** homomorphism
$T\to H_1$ from an $F$-torus, the restriction is the torus pairing
with the induced parameter. In particular its restriction to $Z_1(F)$
is $\lambda_1^{-1}$ in the prime convention, or the auxiliary character
itself in the renormalized convention. These are identities of group
characters. Continuity of the character of $H_1(F)$ is not asserted.
