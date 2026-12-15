# The star sign of one factor under restriction of scalars

`BlockStar.restrictedStarFactor` proves `RestrictedStarFactor F L` for a finite extension of characteristic-zero nonarchimedean local fields with $2$ a valuation unit of $F$. Take polynomials $P$ over $F$ and $Q$ over $L$, and a monic irreducible factor $p$ of $Q$. Use the spectral norm on the algebraic closure of $F$ extending the norm from `LocalGalois.localNormedField`. Assume that distinct $F$-embeddings of $L$ into the closure give coprime images of $Q$, and that for every such image $Q_σ$ and each of its roots $a$,
$$
 |a|=1,\qquad |P(-a)|=|Q_σ(-a)|.
$$
Here $P$ denotes its image in the closure in the evaluation formula.

For $q$ the minimal polynomial over $F$ of the class of $X$ modulo $p$, the sign factor `kpStarSignFactor` for $(P,q)$ equals that for $(Q,p)$. The second component of `kpStarFactorNorms` for $(P,q)$ has the same $F$-valuation as the norm from $L$ to $F$ of that for $(Q,p)$. The rank arguments in the two formulas may be arbitrary natural numbers.

This is the single-factor comparison suggested by the negative evaluation formula for `kpStarSecondEntry`. By `restrictFactor_map` the two root fields are isomorphic over $F$ with corresponding roots. Transport to the root field of $q$ and embed it into the closure. Invariance of the spectral norm under this embedding and the negative evaluation hypothesis give equal norms for the second entries, since the rank contributes only a power of $-1$. If they vanish, the defining defaults agree. Otherwise their quotient and the common root are valuation units. The tame quadratic symbol on two such units is trivial, so multiplicativity and `kpQuadraticSymbol_ringEquiv` give equality of sign factors. Finally all embeddings preserve the spectral norm. Applying the product formula over embeddings for the algebraic norm and using transitivity of norms gives the valuation comparison.
