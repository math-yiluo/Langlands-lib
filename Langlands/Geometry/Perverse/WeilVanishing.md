# Vanishing of the geometric image of Weil morphisms

Let $X$ have finite type over a finite field $k$ and let $\ell$ be
invertible in $k$. Use bounded constructible Weil complexes with
$\overline{\mathbf Q}_\ell$ coefficients. Write $U$ for the functor
forgetting the Weil structure to obtain a geometric derived object and
$F$ for geometric Frobenius on ordinary geometric cohomology.

`Langlands.Geometry.Perverse.WeilVanishingStatement` states the following.

* If $X$ is quasi-separated and $H^0(\bar X,N)^F=0$, every Weil morphism
  from the constant complex in degree zero to $N$ has zero image under $U$.
* If $X$ is separated, the analogous criterion for all Weil morphisms
  $K\to M$ is the vanishing of
  $H^0(\bar X,R\mathcal Hom(K,M))^F$, using `weilHom`.
* For separated $X$, fix an embedding $\iota$ into $\mathbf C$ and real
  bounds $v,w$. Suppose $K$ is $\iota$-mixed of weights at most $v$
  and $M$ satisfies `WeilWeightGE` at $w$, the upper bound $-w$ on
  its Verdier dual. If $v<w+i$ for $i\in\mathbf Z$, every Weil morphism
  $K\to M[i]$ has zero image under $U$.

This is the geometric vanishing implication in the argument of BBD,
*Faisceaux pervers* (1982), Proposition 5.1.15(iii), printed p. 129,
formulated here for the strict derived Weil category. Equal bounds and
$i>0$ give the corresponding weight gap. The first two implications
isolate the fixed-vector argument for the section model of
`WeilComplex.cohomology`. No vanishing in the strict derived category or
vanishing of the entire geometric Hom space is asserted.
