# The field and relative matrix rank of a primary centralizer

This is a rational linear algebra step in the descent to centralizers in Mezo, *Comparisons of general linear groups and their metaplectic coverings II*, §2 and Theorem A(ii). The construction gives coordinates on a single primary block. It concerns rational matrices and makes no assertion about the covering or its measures.

For a primary invertible matrix $x$ of positive size $r$ over a perfect field $F$, let $s$ be its semisimple part and write $V=F^r$. The algebra $E=F[s]$ inside $\operatorname{End}_F(V)$ is a field. Indeed each of its elements is a polynomial in $s$ and hence semisimple. By primarity of $s$ it is either a unit in the endomorphism algebra or nilpotent. The latter case forces zero. Thus multiplication by a nonzero element is injective on $E$, and a finite dimensional domain over $F$ is a field.

`KPPrimaryCentralizer s` packages a finite field extension $E/F$, a positive integer $m$ with $[E:F]m=r$, and an injective $F$-algebra map from $M_m(E)$ to $M_r(F)$ whose image consists exactly of the matrices commuting with $s$. `KPPrimary.centralizer` produces this data for the semisimple part by choosing an $E$-basis of $V$ and restricting scalars. An $F$-linear map commuting with $s$ commutes with every element of $E$ by the universal property of the generated algebra. This gives the reverse inclusion in the range characterization.

The rank relation implies $m\leq r$. If equality holds then $[E:F]=1$, so the injective map of matrix algebras is surjective by equality of dimensions. In particular $s$ commutes with every invertible matrix. Thus `KPPrimaryCentralizer.rank_lt` gives strict decrease for a noncentral $s$.
