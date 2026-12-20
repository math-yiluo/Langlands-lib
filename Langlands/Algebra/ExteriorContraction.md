# Contractions and exterior algebra generators

Let $F$ be a field and let $b_i$ be a basis of an $F$-vector space $V$
indexed by a finite linearly ordered set. Put $E=\bigwedge_F V$ and
write $e_j$ for the image of $b_j$ in $E$.

`Langlands.Algebra.ExteriorContractionStatement` has two parts.

* Let $M$ be a left $E$-module, finite dimensional over $F$, with the
  compatible scalar action. If $F$-linear operators $D_i$ on $M$ satisfy
  $$D_i(e_j x)+e_j D_i(x)=\delta_{ij}x,$$
  then $M$ is free over $E$.
* Let $R$ be a finite dimensional associative $F$-algebra and
  $f:E\to R$ a unital algebra homomorphism. Suppose the same relations
  hold on $R$ with $e_j$ acting by left multiplication by $f(e_j)$.
  If for some $t\in E$ we have $f(t)\ne 0$ and every $f(t)x$ is a
  scalar multiple of $f(t)$, then $f$ is bijective.

The relations impose no commutation conditions among the $D_i$.
For the first assertion one can successively lift a vector annihilated
by the generators and apply `ExteriorSocleStatement`. For the second,
multiplication by $t$ on a free module has at least one independent
image vector per basis vector when $t$ is nonzero.

This is an algebraic input to the exterior algebra argument for group
cohomology associated with Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §7.4.3 and Proposition 7.5.1, pp. 118 and 122. It isolates
the effect of extracting degree-one coefficients from a multiplicative
pullback. In this application the rank-one condition is motivated by
multiplication by a nonzero top class on a connected smooth proper group.
