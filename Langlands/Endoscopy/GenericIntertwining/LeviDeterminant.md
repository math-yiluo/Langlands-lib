# The determinant of the Levi part on a weight space

`LiftScalar.LeviDeterminantStatement` isolates a linear algebra step in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Appendix A.6, proof of Lemma A.6.1, pp. 154–155. The source writes the
parameter at a lift of $-1$ as $m(u)\rtimes u$ and splits the determinant
on each dual weight space into its Levi and pinned parts.

Let $s$ be a finite set in an additive group $T$ and let $t$ be a character
of $T$ with values in the complex units. In the application $s$ consists of
absolute coroots over one dual weight and $t$ evaluates them on a torus
element. `HasWeights` requires a basis in which the Levi matrix is upper
triangular with diagonal $t(\alpha)$, indexed bijectively by $\alpha\in s$.
The order is free and distinct indices may have equal character values.
`LeviPart` requires an identification $j$ of the vector spaces and an action
$A=m(j P j^{-1})$ with this property for $m$. The conclusion is
$$
 \det A = t\left(\sum_{\alpha\in s}\alpha\right)\det P.
$$
The existence of the triangular basis and the geometric identification of
$t$ with the parameter on the torus remain inputs.
