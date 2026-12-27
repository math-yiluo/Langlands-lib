# Iwasawa decomposition on a central height domain

Fix a global component $G_i$ of a global K-group over a number field $F$,
a central torus $Z$, and a finite set $V$ containing the archimedean places.
Write $H$ for the central height subgroup in the product of the corresponding
local components and $p:D\to G_i$ for a rational parabolic inclusion.

`HeightIwasawaStatement` asserts the existence of a compact subgroup $K$ with
$G_i(\mathbb A_F)=p(D(\mathbb A_F))K$. For **every** such $K$ put

$$T=\prod_{v\in V}\operatorname{pr}_v K,$$

where each projection includes the specified identification with the local
component. `GlobalKGroup.productOfProjections` forms this subgroup, allowing
the choices of elements of $K$ to vary independently at each place.
Then $T$ lies in $H$, is compact there, and

$$H=P T,\qquad P=H\cap p\left(\prod_{v\in V}D(F_v)\right).$$

Here $P$ can be any subgroup of $H$ with precisely the indicated membership
condition. No maximality of $K$ or $T$ is required for this factorization.

This is a derived step for the compact averaging in ordinary induction in
Arthur, *A stable trace formula I*, §1 (1.7) and §2, pp. 30–34. It combines
adelic parabolic Iwasawa existence (`parabolicIwasawaStatement`) with the
vanishing of character logarithms on compact subgroups, applied after
reinserting a single local coordinate.
