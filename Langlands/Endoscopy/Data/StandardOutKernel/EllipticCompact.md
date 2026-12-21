# A compact subgroup of `Ĝ` containing an elliptic element

Let $\hat G\subseteq\mathrm{GL}_n(\mathbb C)$ be the dual group of a matrix L-group that is
cut out by polynomials in the entries (`MatrixLGroup.Algebraic`). This file shows that an
element of $\hat G$ that is diagonalizable with eigenvalues of absolute value $1$ lies in a
compact subgroup of $\hat G$.

## Statements

- `isClosed_dual`: $\hat G$ is closed in $\mathrm{GL}_n(\mathbb C)$.
- `circleDiagonal Q` is the homomorphism $(S^1)^n\to\mathrm{GL}_n(\mathbb C)$,
  $z\mapsto Q\,\mathrm{diag}(z)\,Q^{-1}$, built from `Circle.toUnits`,
  `GeneralLinear.Iwasawa.diagonalUnits` and conjugation by $Q$. `circleDiagonal_val`
  computes its matrix, and `continuous_circleDiagonal` shows that it is continuous.
- `exists_compact_subgroup_of_elliptic`: if $s'\in\hat G$ and
  $s'=Q\,\mathrm{diag}(\mu)\,Q^{-1}$ with all $|\mu_i|=1$, then some compact subgroup
  $H\le\hat G$ contains $s'$.

## Proofs

*Closedness.* $\hat G$ is the intersection, over all polynomials $p$ in the entries
vanishing on $\hat G$, of the zero sets of $x\mapsto p(x)$. Each zero set is closed, since
evaluation of a multivariate polynomial is continuous (`MvPolynomial.continuous_eval`) and
the entries of an invertible matrix depend continuously on it. The inclusion of $\hat G$
in the intersection is immediate, and `MatrixLGroup.Algebraic` gives the converse.

*Continuity.* The matrix $Q\,\mathrm{diag}(z)\,Q^{-1}$ depends continuously on $z$. The
inverse of `circleDiagonal Q z` is `circleDiagonal Q z⁻¹`, which is continuous as well, and
`Units.continuous_iff` combines the two.

*Compact subgroup.* Take $H=(\text{range of }\texttt{circleDiagonal }Q)\cap\hat G$. The
range is compact as the continuous image of the compact group $(S^1)^n$, and $\hat G$ is
closed, so $H$ is compact. It is a subgroup of $\hat G$. The numbers $\mu_i$ define a point
$z\in(S^1)^n$ with `circleDiagonal Q z` $=s'$, so $s'\in H$.
