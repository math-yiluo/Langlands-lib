# Proof of exponential coordinates in the regular centralizer

`splitCentralizerExp` uses the submodules $B_k$ of matrices supported at least
$k$ steps below the diagonal. Matrix multiplication gives
$B_k B_l \subseteq B_{k+l}$ and $B_d=0$ in dimension $d$.

The weighted shift calculation in `SplitCentralizerProof` expresses matrices
commuting with $Y$ as polynomials in $Y$. They commute with each other and
are lower triangular. The Lie centralizer is spanned by the odd powers, hence
lies in $B_1$. In particular $X^d=0$ for each of its elements. For
$X\in B_k$ with $k\ge1$, the finite exponential satisfies
$\exp X-1-X\in B_{k+1}$. The exponential therefore has unit diagonal and
determinant one. It preserves the defining form by `Pinned.exp_preserves`,
commutes with $Y$ and is multiplicative on sums of commuting elements.
If $\exp X=1$, the same estimate successively places $X$ in every $B_k$,
so the homomorphism is injective.

For a centralizing point $g$, its adjoint with respect to the form is
$g^{-1}$. Thus $g-g^{-1}$ belongs to the Lie centralizer, so $g$ and
$g^{-1}$ have identical diagonal entries. As lower triangular matrices
they have reciprocal diagonal entries as well, proving the sign assertion.

When the diagonal is one, $g-1\in B_1$. More generally, if $g-1\in B_k$
for $k\ge1$, take $X=(g-g^{-1})/2$. Then
$$
g-1-X=(g-1)^2g^{-1}/2\in B_{k+1}.
$$
Consequently $X\in B_k$ and $g-\exp X\in B_{k+1}$. Left multiplication by
$(\exp X)^{-1}$ shows that the new group element differs from the identity
by an element of $B_{k+1}$. Induction on how many steps remain to reach
$B_d$ proves membership in the exponential image.
