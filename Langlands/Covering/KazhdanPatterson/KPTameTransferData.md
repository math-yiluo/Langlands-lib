# Cyclic induction data from the radical field

`kpTameTransferData` proves `KPTameTransferData F E n`. Suppose a characteristic-zero nonarchimedean local field $F$ contains a primitive $n$th root of unity. Let $x\in F^\times$ and let $E$ be a finite extension isomorphic over $F$ to the splitting field of $X^n-x$, with a specified root $y$ and a valuation admitting a uniformizer from $F$. Suppose the complex units character $\chi$ of $F^\times$ has kernel equal to the norm subgroup from the splitting field.

The kernel equals the norm subgroup from $E$ and has index $d=[E:F]$. There are a circle-valued character $\kappa$ with the same complex values and a generator $\sigma$ exhibiting $E$ as a cyclic algebra of degree $d$. For every rank $m$ there exists $e_0$ of valuation one satisfying $\sigma(e_0)=(-1)^{m(d-1)}e_0$.

The proof transports the Galois property and norm subgroup along the field isomorphism. The injective Kummer character on the Galois group embeds it into the cyclic group of roots of unity. A generator has the required order and fixed field by Galois theory. The local class field theory norm index formula gives the finite index used to realize $\chi$ on the circle. Finally `exists_ne_zero_sign_eigenvector` supplies a nonzero eigenvector, and division by a suitable integral power of the given uniformizer normalizes its valuation while preserving its eigenvalue.
