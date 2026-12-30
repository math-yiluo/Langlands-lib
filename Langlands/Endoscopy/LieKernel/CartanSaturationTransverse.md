# The centralizer and the transverse determinant

For $s$ with semisimple adjoint write $H=\ker(\operatorname{ad}s)$ and $P=[s,L]$.
These are complementary. The action of $w\in H$ on $P$ is the endomorphism $D(w)$ of
`Langlands.Algebra.adjointCentralizerTransverseAction`. If $D(z)$ is invertible then
$P\subseteq[z,L]$ by surjectivity. This provides the tangent directions needed by
`ChartStatement` at $z$.

When $D(w)$ is invertible, addition identifies $\operatorname{ad}_L w$ with the product of
$\operatorname{ad}_H w$ and $D(w)$. In particular the kernel lies in $H$. The conjugacy and product
formulas for `detModuloKernel` in `LeviDiscriminantProof` give
$$
  D_L(w)=D_H(w)\det D(w)
$$
where $D_L,D_H$ denote the discriminants before taking absolute values. In coordinates $\det D(w)$
is continuous. Over a nonarchimedean local field its normalized absolute value is thus constant
near $z$ when $D(z)$ is invertible. `Descent.transverse_factor` obtains the corresponding constant
positive ratio of the half-discriminant factors by taking square roots.

`Descent.restrict_equiv` uses the definition of $H$ alone. An automorphism fixing $Z(H)$ pointwise
fixes $s$, preserves its centralizer in both directions, and restricts to an automorphism of $H$
fixing its centre pointwise.
