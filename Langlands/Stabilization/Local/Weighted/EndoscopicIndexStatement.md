# Kernel formula and factorization of the endoscopic weight

`EndoscopicIndexLaws` gives the index calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.12(1)–(2), pp. 230–231, and the coefficient factorization used in II.2.5, p. 266.

With the common torus notation of `EndoscopicIndex`, assume $G\le M$, $G'\le M'$ and $A G'=M'$ for $A=M\cap M'$. The last equality expresses surjectivity on representatives. Then $\varphi:A/B\to M'/G'$ is surjective, with $B=G\cap G'$, and

$$|\ker\varphi|=[A\cap G':B],\qquad c_G=|\ker\varphi|\,c_M.$$

Both identities use `Nat.card` and relative indices, with zero denoting infinite cardinality. For $c_G\ne 0$ the elliptic weight is therefore $|\ker\varphi|^{-1}$. The product hypothesis isolates the input from the geometry of the dual tori used in MW before (2).

The other conclusions are the zero branch for nonelliptic ambient datum, the reciprocal specialization at Levi index one of II.1.10, and transitivity for a chain of three indices. In the latter, the intermediate index must be nonzero and ellipticity at the top must imply ellipticity in the middle. Thus the factor for the full chain is the product of those for its two steps, as used when regrouping the Levi sums in II.2.5.
