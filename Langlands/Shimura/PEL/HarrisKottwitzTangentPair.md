# Determinant factorization along the tangent space

`TangentPair` abstracts the linear algebra of a half-dimensional tangent space $T$ in a polarized residue space $X$. It requires an injective map $i$ and a perfect pairing that vanishes on the image of $i$.

Pairing against $i(T)$ gives a surjection from $X$ onto the dual of $T$, by surjectivity of the dual of an injection. The kernel contains $i(T)$ by isotropy, and equality follows by rank-nullity. An operator on $X$ acting by $b$ on $T$ with adjoint acting by $c$ on $T$ induces the transpose of $c$ on this quotient. `TangentPair.det` applies the subspace and quotient determinant formula and invariance under conjugation and transposition. `TangentPair.det_sum` gives the same factorization for the linear combinations used to evaluate a determinant polynomial on an order basis.
