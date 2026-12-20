# Vanishing in the derived category of Weil sheaves

Let $X$ be of finite type over a finite field $k$, and let $\ell$ be
invertible in $k$. Write $H^j$ for ordinary geometric cohomology with
its Frobenius action. The unit is the constant $\overline{\mathbf Q}_\ell$
placed in degree zero.

`WeilExtVanishingStatement` gives three criteria for vanishing of maps in
the derived category of Weil sheaves.

* On quasi-separated $X$, if $H^0(N)$ and $H^{-1}(N)$ have no nonzero
  Frobenius fixed vectors, every map from the unit to $N$ vanishes.
* On separated $X$, the same condition for $N=R\mathcal Hom(K,M)$
  implies that every map $K\to M$ vanishes.
* On separated $X$, fix $\iota:\overline{\mathbf Q}_\ell\hookrightarrow
  \mathbf C$. Suppose $K$ has weights at most $v$ and $M$ has weights
  at least $w$ in the dual sense. For $i\in\mathbb Z$ satisfying
  $v+1<w+i$, every map $K\to M[i]$ vanishes.

These criteria adapt the argument of Beilinson, Bernstein and Deligne,
*Faisceaux pervers*, Astérisque 100 (1982), Proposition 5.1.15, p. 129,
to the strict derived Weil category. The numerical gap allows arbitrary
real bounds and ensures positive lower weight in both degrees of the
cohomology of the shifted internal Hom. The assertion concerns derived
Weil morphisms. The geometric complex can have additional morphisms.
