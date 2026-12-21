# Assembling right self-adjunctions on a full subcategory

Let $H$ be a contravariant additive endofunctor of smooth representations, preserving an object property $Q$. Suppose we have a finite category decomposition indexed by $i$, a natural comparison of $H$ with $K_{n(i)}$ on the $i$th summands, and adjunctions $K_t^{\mathrm{rightOp}}\dashv K_t$. Assume that, for $X,Y$ in $Q$, the spaces of maps $X_i\to K_{n(j)} Y_j$ vanish whenever $n(i)\ne n(j)$.

`blockAdjunction` constructs $A^{\mathrm{rightOp}}\dashv A$, where $A$ is the restriction of $H$ to the full subcategory on $Q$. The proof passes through the matrix of a pairing $X\to H Y$. At indices of equal size, `transposeEntry` uses the given adjunction to transpose an entry, including when the two summands belong to distinct blocks of the same size. At indices of different sizes, there is a unique map on both sides. This gives natural equivalences on entries. Exchanging the indices and using the inverse matrix equivalence gives `blockTranspose`. The two naturality identities on entries imply the identities for the whole pairing, which give the adjunction by the hom-set criterion.

The construction is a categorical deduction for the connected Aubert induction comparison of AGIKMS, Appendix B, Theorem B.2.3(5). Only the vanishing assumption and the restriction of $H$ use the property $Q$.
