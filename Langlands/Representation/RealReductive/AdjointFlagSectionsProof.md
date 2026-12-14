# Finite frames for the complex adjoint group

In `adjointFlagSections` let $H$ be the closed group of automorphisms
fixing the center pointwise. Each $\operatorname{ad}x$ belongs to its Lie
algebra by the exponential invariance theorem of `AdjointCentralizerGroup`.
The exponential generation theorem puts the inner automorphism group
in the identity component of $H$. Conversely, an element of the Lie
algebra of $H$ is a derivation killing the center. In particular it kills
$1\otimes\mathfrak z$ for the center of the real Lie algebra. The positive
adjoint form and `exists_eq_ad_of_complex_derivation` therefore express
this derivation as $\operatorname{ad}x$.

The upper endomorphisms form a closed complex subalgebra and the inverse
of an upper unit is upper by `WeightedBasisFiltration`. Thus the upper
elements of $H$ form a closed subgroup $P$. If $x$ has only nonnegative
weights, grading of the bracket makes $\operatorname{ad}x$ upper.
The exponential series remains in the subalgebra, so this inner derivation
belongs to the Lie algebra of $P$. Splitting vectors by weight now gives
$$
 \operatorname{Lie}(H)=W+\operatorname{Lie}(P),\qquad
 W=\operatorname{ad}(L_{<0}).
$$

Write $T$ for the complex trace pairing and $b_i$ for the given basis.
On the endomorphism algebra take the real bilinear form
$$
 B(U,V)=\sum_i\operatorname{Re} T(Ub_i,(Vb_i)^\dagger).
$$
It is positive on the diagonal away from zero since a nonzero map is
nonzero on some basis vector. For $x^\dagger=-x$, the bracket identity for
the dagger and invariance of $T$ give
$B(\operatorname{ad}x\circ U,U)+B(U,\operatorname{ad}x\circ U)=0$ term by
term. Applying `compactSkewSubgroup` gives a compact subgroup $K$ of $H$
whose Lie algebra contains these derivations.

For $x$ strictly negative and $y$ nonnegative write
$x+y=(x-x^\dagger)+(x^\dagger+y)$. The first term is skew and the second
is nonnegative by hypothesis. This gives the second spanning equality
$\operatorname{Lie}(H)=\operatorname{Lie}(K)+\operatorname{Lie}(P)$.
Applying `compactFlagSections` with $W$ and viewing the finite set of
representatives in $H$ proves the assertion.
