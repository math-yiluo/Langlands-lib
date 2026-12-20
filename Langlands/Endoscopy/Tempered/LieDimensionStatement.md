# Dimension bounds for classical matrix Lie algebras

`Langlands.Endoscopy.Tempered.LieDimensionStatement` gives lower bounds over a
characteristic-zero field $F$ for the dimensions of the infinitesimal
isometry spaces used in the matrix trace calculation. The Gram matrices
are those of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix A.3. These bounds are linear algebra consequences of the matrix
equations, useful when applying the triangular decomposition in D.5.

| Matrix Lie algebra | Lower bound over $F$ |
| --- | --- |
| $\mathfrak{sp}_{2n}$ | $n(2n+1)$ |
| $\mathfrak{so}_{2n+1}$ | $n(2n+1)$ |
| $\mathfrak{so}_{2m+2}$ on $m$ hyperbolic planes and $\langle 2,-2d\rangle$ | $(m+1)(2m+1)$ |
| $\mathfrak u_n$ for the signed antidiagonal | $n^2$ |

The parameters $m,n$ are natural numbers. In the even orthogonal case
$d\in F^\times$ is arbitrary. The unitary case uses a nonsquare
$a\in F^\times$ and the quadratic extension determined by $a$.
