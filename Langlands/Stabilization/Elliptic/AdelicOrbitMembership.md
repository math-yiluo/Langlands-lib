# Descent of membership in a closed geometric orbit

`Langlands.Stabilization.Elliptic.adelicLocus_factors` relates the conjugacy
condition in `adelicLocus` to the adelic points of a closed subscheme. This is
the containment needed to apply compactness on the closed subscheme when
counting adelic classes.

Let $F$ be a number field, $G$ an affine group scheme over $F$, $i:O\to G$ a
closed immersion over $F$, and $x\in G(\bar F)$. Assume that on every test
scheme $W$ over $\bar F$ each conjugate of the pullback of $x$ factors through
$i$. Write $A=\mathbb A_F$ and $B=A\otimes_F\bar F$. If $a\in G(A)$ becomes
conjugate to $x$ in $G(B)$, the theorem gives a point of $O(A)$ mapping to
$a$.

## Proof

The two maps $p:\operatorname{Spec}B\to\operatorname{Spec}A$ and
$u:\operatorname{Spec}B\to\operatorname{Spec}\bar F$ come from the two tensor
inclusions. The defining equality of conjugacy classes in `adelicLocus`,
read in reverse, gives conjugacy of $x\circ u$ to $a\circ p$. Applying the
hypothesis with $W=\operatorname{Spec}B$ gives a factorization
$a\circ p=i\circ t$.

Since $F\to\bar F$ is injective and $A$ is flat over $F$,
`Algebra.TensorProduct.includeLeft_injective` gives injectivity of $A\to B$.
Thus $p$ is schematically dominant by
`GroupScheme.isSchemeTheoreticallyDominant_specMap`. Its ideal-sheaf kernel
is zero. The factorization and `Scheme.Hom.ker_comp` now give

$$
\ker(i)\subseteq\ker(i\circ t)=\ker(a\circ p)=\ker(a).
$$

`ImageGeneration.exists_over_factor_of_ker_le` converts this containment
into the desired factorization over $F$. This argument uses the closed
immersion and the stated containment of conjugates on all tests. It requires
no descent of the conjugating element.
