# The weighted shift for an unramified character of full order

`kpUnramifiedWeightShift` gives the principal-unit shift comparison of
`kpWeightedUnitShift` for an arbitrary characteristic-zero nonarchimedean local field
$K$ and a complex character $\chi$ of $K^\times$ trivial on integral units, with kernel
of index $d=m+1$. The weight on $\mathrm{GL}_d(K)$ is $\chi\circ\det$.

Let $u$ and $b$ be integral invertible matrices with $b$ regular semisimple and
$u=\eta(1+\pi^k b)$ for $\eta$ a principal unit, $\pi$ a uniformizer and $k\ge 0$.
Assume that the conjugates of $b$ and $g$ by any given $y$ are integral invertible
simultaneously, and that $\chi(\det y)=1$ on this support. The conclusion is the
relative unit comparison on the common centralizer quotient, with coefficients $A$
on the weighted $u$ side and $B$ on the ordinary $g$ side whenever
$B=A(-1)^{(d-1)k}q^{(d-1)dk/2}$, where $q$ is the residue cardinality.

For a $p$-adic field the character has values of norm one since each element raised
to the kernel index is in the kernel. The resulting circle character is continuous
by openness of the integral units. `exists_unramified_normSubgroup_le` gives an
unramified abelian extension of degree $d$ whose norm subgroup is contained in the
kernel. The norm index formula `normSubgroup_index_eq_finrank` makes this containment
an equality. Thus `kpWeightedUnitShift` applies. Finally `CharZeroLocalField.padicField`
realizes $K$ over the $p$-adic numbers for its residue characteristic, and uniqueness
of the topological data identifies the given topology and valuation with the canonical
ones in that realization.
