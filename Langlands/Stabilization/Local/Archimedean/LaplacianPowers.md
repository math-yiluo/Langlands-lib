# Uniform reduction of powers of the Laplacian

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.8.7 (5), printed p. 1132, and the use of transposes on p. 1133.

In orthonormal coordinates on the real torus Lie algebra, `laplacianSymbol n`
is $\varpi=\sum X_i^2$ in $B=\mathbb C[X_1,\ldots,X_n]$. The transpose of a
constant-coefficient operator for the bilinear integral pairing replaces
$X_i$ by $-X_i$ and fixes scalars. This substitution is `transposeSymbol`.

For `hc` one takes the symbol map `T.hc` on the restricted centre in
`RealKData.Torus`. Its domain can be a type of labels since the proof only
uses the image. `FiniteCentreImage` requires that the image be a complex
subalgebra $A$ preserved by the transpose and that $B$ be a finite $A$-module.
The latter is the finiteness used by the authors. Transpose stability is made
explicit to justify the choice of even coefficients. In the realization by
restriction of Weyl-invariant polynomials to a linear subspace it comes from
commutation of negation with linear Weyl actions and the restriction map.
This statement assumes these properties of the image.

`LaplacianPowersStatement` gives a single $r>0$ independent of $m$ and, for each
$m\ge 0$, central elements with even symbols satisfying
$$
\varpi^{mr}=\sum_{i=0}^{r-1}\operatorname{hc}(z_i)\varpi^{mi}.
$$
Here $i=r-j$ for the index $j$ in (5). Evenness is a property of a suitable
choice, since the monic relation alone need not determine its coefficients.
The proof also works for $m=0$.
