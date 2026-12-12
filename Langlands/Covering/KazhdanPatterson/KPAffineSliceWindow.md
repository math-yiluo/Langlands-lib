# Clopen windows for the affine slice of a semisimple unit

Let $R$ be a nontrivial finite-dimensional semisimple normed algebra over a complete, locally compact, perfect nontrivially normed ultrametric field $F$. For a unit $g$, let $S$ be the fixed algebra for conjugation by $g$. It equals the centralizer of $g$ in $R$. The map `kpAffineSlice` sends $x\in S$ to $g(1+x)$. It intertwines the action of $S^\times$ by conjugation on $S$ with conjugation by the corresponding ambient units on $R$.

Suppose left multiplication by $g$ is semisimple. The theorem `exists_kpAffineSlice_window` shrinks any $S^\times$-invariant neighborhood of zero in $S$ to an invariant clopen neighborhood $V$ whose affine image has clopen $R^\times$-saturation in $R$. This is an auxiliary construction for the semisimple descent of Li, *La formule des traces pour les revêtements de groupes réductifs connexes II*, §4.2, pp. 818–820. It follows from two applications of `exists_clopen_neighborhood_conjugate_into_slice`.

First, `isSemisimpleRing_centralizer_of_isSemisimple` gives semisimplicity of $S$. At zero in $S$, the neighborhood theorem gives an invariant clopen neighborhood $W$ whose elements are conjugate into a ball contained in the given neighborhood. Invariance of the latter yields the inclusion of $W$.

Next choose a radius so each centralizer element $z$ of norm less than that radius satisfies $g^{-1}z\in W$. At $g$ in $R$, the neighborhood theorem gives an invariant clopen neighborhood $T$ in which each element is conjugate to such a $g+z$. Intersect $W$ with the inverse image of $T$ under the affine slice. The resulting set $V$ is invariant by equivariance. Its affine image has saturation exactly $T$, since $g+z=g(1+g^{-1}z)$.
