# The mixed sign in the smaller packet

`MixedSignStatement` combines `MixedTransitionStatement`, `MixedCrossStatement` and `MixedPairingStatement` for the application of Corollary 4.5.3 in Lemma 7.6.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 94–97 and 135. All three statements are explicit premises.

Write $X=(P,L)$, where $L$ is the last occurrence and $A$ is a distinguished occurrence in $P$. The A-representations have common parity, and all except possibly $A$ are tempered. For the application $X$ represents the hatted mixed parameter, $A=\rho_1\boxtimes S_{2x}\boxtimes S_2$, and $L=\phi_{\rm GL}$. Write $e(Y)$ for the sign `MixedCross.sign` of the infinitesimal classes of a family $Y$.

For both $Y=X$ and $Y=P$, `MixedSign.Operators` specifies a nonsplit sequence of smooth representations of the general linear group of dimension $\sum_{j\in Y}d_j$ over $E$, with the canonical topology and the pinned twist for the specified field automorphism. Use the signed action and normalized families of `MixedTransition.Comparison`. The scalar on the submodule is $e(Y)$. The scalar on the quotient is the product of the factor signs at zero for $X$, and the positive factor sign at the chosen representative $s$ for $P$. Naturality uses the inverse gamma products
$$
  n_Y(B)=\left(\prod_{j\in Y,\ j\ne k}\gamma(\widehat X_j,{}^cB)\right)^{-1}
$$
for $B=\widehat A$ and $B=A^A$, respectively, with $k$ the position of $A$. Here $A^A$ is the diagonal restriction placed in the Arthur factor. The first normalizer must be nonzero in a punctured neighborhood of zero. The same additive character and Haar measure are used throughout. The quotient $n_Y(A^A)/n_Y(\widehat A)$ is the transition product of `MixedCross`.

On the packet side assume the signed comparison of `MixedPairing`, paired packets, independence and ECR2 at the target, and negative factor sign $e((L))$ at $s$. If $j$ is a singleton occurrence on the hatted side and $b$ labels its dual on the target side, the function
$$
  \frac{e(X)}{e(P)e((L))}
  \frac{\gamma({}^c\widehat L,A^A)}{\gamma({}^c\widehat L,\widehat A)}
$$
extends holomorphically at zero with value $\langle U(s),b\rangle/\langle s,j\rangle$, where $U$ is the transport of representatives in the comparison.

This calculation is conditional on the operator and endoscopic comparisons. It leaves the realization of the parameters, the choice of representative for the reflection, and the construction and normalization of the actions to the application.
