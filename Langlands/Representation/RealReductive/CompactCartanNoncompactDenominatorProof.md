# Orientation and the noncompact denominator

`compactCartanNoncompactDenominator` proves `CompactCartanNoncompactDenominatorStatement`. Let $P$ be the positive roots, $C$ the compact positive roots and $N=P\setminus C$. Write $Y=\operatorname{Ad}(n^{-1})X$. The compact Cartan normalizer result places $n$ in $K$.

## Determinants on the root spaces

The adjoint action has determinant one on $\mathfrak g_{\mathbb C}$ for all elements of $G$ and on $\mathfrak k_{\mathbb C}$ for elements of $K$. In both cases preservation of a nondegenerate trace pairing makes the square of the determinant one. Continuity and connectedness of the respective groups then give the value at the identity. For the restriction to $\mathfrak k_{\mathbb C}$, `det_restrict_k` proves continuity entry by entry by extending the coordinate forms to $\mathfrak g_{\mathbb C}$.

For each $\alpha\in N$, choose a nonzero root vector and normalize its dagger in the opposite root line to give trace pairing one. These vectors for all signed roots in $\pm N$ are independent. In `complement`, their span meets $\mathfrak k_{\mathbb C}$ trivially since the Cartan involution acts on them by $-1$. The root decomposition proves that their span together with $\mathfrak k_{\mathbb C}$ fills the Lie algebra, since the Cartan and all compact root spaces lie in $\mathfrak k_{\mathbb C}$. Comparison with the real Cartan decomposition gives $2|N|=\dim_{\mathbb R}\mathfrak p$.

The representative preserves compactness of root lines because its adjoint action commutes with the Cartan involution. Thus it permutes the signed noncompact roots. In `orientation` the determinant on their span is the sign of this permutation times the product of the scalar multipliers on the lines. Multipliers on opposite roots multiply to one by the chosen normalization. The full and compact determinants above imply that the permutation has sign one.

## Product of half-root differences

Put $D(z)=e^{z/2}-e^{-z/2}$. The signed permutation first swaps the two signs in each pair whose positive member is sent to a negative root, then permutes the pairs. The latter permutation has sign one. Since $D$ is odd, `invariant` obtains
$$
\prod_{\alpha\in N} D(\alpha(Y))=\prod_{\alpha\in N} D(\alpha(X)).
$$
`factor` uses $1-e^z=-e^{z/2}D(z)$ at $Y$ and $D(z)=e^{z/2}(1-e^{-z})$ at $X$. This gives the sign $(-1)^{|N|}$ and the exponential of the sum of the two evaluations of $\rho(P)-\rho(C)$ by `rho_sub`. The split component has dimension zero for a compact Cartan, so the sign exponent equals the one in the statement. No division by a root factor is needed, even at singular elements.
