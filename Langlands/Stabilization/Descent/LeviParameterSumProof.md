# Comparing the two sums over a relative torus

`leviParameterSum` proves `LeviParameterSumStatement`, the inner
change of summation in Mœglin–Waldspurger VI.6.5 (2)–(3).

First apply `ellipticParameters` to the chosen ambient data. Their
representatives commute because their Levi central factors commute
with one another and with $s_0$. The ratio of two representatives is
the image of $z_u z_y^{-1}$, so it commutes with the indicated lifts
in the endoscopic L-subgroup. If this ratio is in the fixed ambient
centre, the evaluations of $z_u$ and $z_y$ agree on $i(X)$. Since
$X\to X_\Gamma$ is surjective, the two chosen fixed points coincide,
and applying $\pi$ gives $u=y$. This proves finiteness of $S$.

For each $y\in S$, `leviSplitCharacters` gives a surjection $q_y$ on
split lattices and an injection $f_y:X_\Gamma\to\ker q_y$. The latter
intertwines $\theta$ with the restricted twist $u_y$ and preserves the
absolute determinant on the quotient by fixed vectors. The kernel of
$q_y$ is finite free over $\mathbb Z$, as a submodule of the finitely
generated torsion-free split lattice of $B$. Apply
`relativeDeterminant` to its inclusion and $q_y$. This gives
semisimplicity at one for $u_y$, which descends to $\theta$ by
injectivity of $f_y$, and the equality

$$i'_y=\operatorname{quotientDet}(u_y)\,i_y
      =\operatorname{quotientDet}(\theta)\,i_y.$$

If $S$ is nonempty, any one of its members now gives the lattice and
semisimplicity hypotheses of `torusParameter_count`. This proves
finiteness of $\pi^{-1}S$ and evaluates the sum of the pullback of
$y\mapsto i_y f(y)$ as the sum on $S$ multiplied by
$\operatorname{quotientDet}(\theta)$. Distributing the factor and using
the equality above gives the primed sum. If $S$ is empty, both sums
vanish and all pointwise conclusions are vacuous.
