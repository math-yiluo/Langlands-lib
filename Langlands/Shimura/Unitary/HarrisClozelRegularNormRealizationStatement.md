# Realizing a regular twisted norm on the quasi-split group

`Langlands.Shimura.ClozelPadicPlace.HarrisClozelRegularNormRealizationStatement`
states the following matrix form of the rationality input for local association.
Let $E/k$ be a quadratic extension of nonarchimedean local fields of characteristic
zero, with the module topology on $E$. Write $c$ for its nonidentity involution,
$J$ for the antidiagonal matrix with ones on the antidiagonal, and
$\theta(g)=J c(g)^{-\mathsf T}J$ on $G=\mathrm{GL}_n(E)$.
For every $n\ge 0$ and every $\delta\in G$ such that $a=\delta\theta(\delta)$
has separable characteristic polynomial there exists a $\gamma\in G^\theta$
conjugate to $a$ by an element of $G$. No choice of measures is involved.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §4.3, p. 122 after (4.6),
recalls stable norm realization on the quasi-split inner form in the global
setting. Lemme 4.10 on p. 128 assumes such realization on the group being
used locally. The present statement concerns the quasi-split local model
alone (`clozel-1991-selfdual-galois`, SHA-256
`9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`).

The local specialization follows mathematically from Kottwitz, *Rational
conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), §4,
pp. 790–791, definition of c-completeness and Theorem 4.1
(`kottwitz-1982-rational-conjugacy-classes`, SHA-256
`ec03ca86863460971ac845f2b3b85b5e046eed6e307419496027a15951ee95e3`).
Indeed, the unitary group splits over $E$, and $\theta(a)=\delta^{-1}a\delta$
shows that the semisimple geometric conjugacy class descends to $k$. The
initial isotropic coordinate flag exhibits quasi-splitness and the derived
group is simply connected, becoming $\mathrm{SL}_n$ over $E$ for $n\ge 2$
and trivial in smaller ranks. Thus the class contains a rational point. In
positive rank, equal separable characteristic polynomials imply conjugacy
over $E$ by the cyclic vector theorem. In rank zero there is only one matrix.
This module states the conclusion without formalizing this argument.
