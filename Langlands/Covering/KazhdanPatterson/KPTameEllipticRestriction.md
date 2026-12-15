# Integral restriction of scalars in the elliptic case

`kpTameEllipticRestriction` proves `KPTameEllipticRestriction F n`. Suppose the characteristic-zero nonarchimedean local field $F$ contains a primitive $n$th root of unity, with $n>0$. Fix $x\in F^\times$ and a predicate on pairs of matrices of any common rank that descends under simultaneous integral conjugation.

Consider an integral topological Jordan decomposition $g=su$ of positive rank with $g$ regular elliptic, $g^n$ and $u$ regular semisimple and $s^n=xI$. It suffices to verify the predicate on $(g,u)$ in the following coordinates, with these regularity properties and the Jordan decomposition retained.

* The extension $E$ is isomorphic over $F$ to the splitting field of $X^n-x$, and a uniformizer in $E$ comes from $F$. A generator $y$ satisfies $y^n=x$ and $y^a=1$ for a natural number $a$ of valuation one in $F$.
* In restriction of scalars for a basis that detects the integer lattice coordinatewise, $s$ comes from $yI$ and $u$ from an integral invertible matrix $z$ over $E$. Restriction identifies the general linear group over $E$ topologically with the centralizer of $s$ and identifies its standard compact subgroup by inverse image.

The proof combines `kpTameEllipticCoordinates` and `kpTameIntegralRestriction`. Commutation puts $g$ and $u$ in the centralizer of $s$. The first result gives its field coordinates and the second supplies a single integral conjugation realizing those coordinates for every matrix. Conjugation transports the whole centralizer isomorphism by `twistedCentralizerConj`. Membership in the integral subgroup is unchanged under this conjugation, and the decomposition and regularity assumptions transport with the pair.
