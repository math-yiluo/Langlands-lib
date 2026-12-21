# Matrices of pairings

Let $X=\bigoplus_i X_i$ be the chosen finite decomposition of a smooth representation by a category decomposition. For an additive functor $F$ to a preadditive category, `mapBlockHomEquiv` identifies maps out of $F X$ with families of maps out of the $F X_i$. The inverse sums the given components after the images of the projections. The two identities follow from the sum decomposition of the identity and the compositions of inclusions with projections.

Suppose $H$ is a contravariant additive endofunctor and we have isomorphisms from $H(Y_j)$ to $K_{n(j)}(Y_j)$ on the summands. Applying the preceding construction to the identity and to the functor from smooth representations to the opposite category induced by $H$ gives `blockPairingEquiv`,
$$
\operatorname{Hom}(X,H Y)\simeq\prod_{i,j}\operatorname{Hom}(X_i,K_{n(j)} Y_j).
$$
The entry formula restricts along both inclusions and then uses the given isomorphism. The formula is natural in the first argument, and is natural in the second when the comparison isomorphisms are natural on summands.

This is an internal tool for assembling the terminal adjunctions in the comparison for AGIKMS, Appendix B, Theorem B.2.3(5). The indices may have repeated sizes $n(j)$.
