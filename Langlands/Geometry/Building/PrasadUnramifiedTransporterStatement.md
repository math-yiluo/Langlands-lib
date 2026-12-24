# Transport up to the whole-apartment zero fixer

`Langlands.Geometry.Building.PrasadUnramifiedTransporterStatement` isolates
the apartment geometry in the local-field setting of Prasad, *A new approach
to unramified descent in Bruhat–Tits theory*, Theorem 3.1, pp. 19–20.
It is a derived step using Kaletha–Prasad's zero group (Definition 2.6.23),
apartment comparison (§4.2, especially Proposition 4.2.24) and unramified
descent (§9.2.1).

Let $F$ be a nonarchimedean local field and $K$ its maximal unramified
extension. For an affine group scheme $G/F$ take actual
`MaximalUnramified.BuildingData` $B$ for $G_K$ (in particular, $G_K$ is
connected reductive), `SemilinearApartmentData` $A$ and an
`UnramifiedZeroDatum` $E$. Write $U$ for the image of the apartment map,
$N$ for the rational normalizer of its maximal split torus over $K$, and
$Z=E.\mathrm{zeroPoints}$ for the zero subgroup in $G(K)$.

Take $t\in G(K)$ with $U\cap tU$ nonempty. Suppose there are regular
apartment points $x,y$ such that for every $\sigma\in\mathrm{Gal}(K/F)$

* $d=t^{-1}\sigma(t)$ belongs to $N$,
* the apartment action of $A$ at $\sigma$ is an affine equivalence $e$
  preserving the affine roots,
* $x,e(x)$ have the same root signs, as do $y,d\cdot e(y)$.

These are chamber stability conditions in the first and second charts,
respectively. Then there exists $r\in Z$ with $t^{-1}r\in N$ fixing
$U\cap tU$ pointwise (the element fixing it is $r$), such that
$$
r^{-1}\sigma(r)\in Z\cap\operatorname{Fix}(U)\qquad\text{for all }\sigma.
$$
In particular $r$ carries $U$ to $tU$. There is no boundedness hypothesis
on the intersection. The use of the zero subgroup on both sides makes the
conclusion suitable for a subsequent rational descent argument. No
rationality of $r$ is asserted here.
