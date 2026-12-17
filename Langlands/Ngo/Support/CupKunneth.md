# Künneth expansions with a proper first factor

Let $K$ be a separably closed field of positive characteristic and $\ell$
a prime different from the characteristic. For a proper $K$-scheme $X$,
`CupKunnethStatement` gives a finite family $(b_j)_{j\in I}$ of homogeneous
classes of integer degrees $d_j$ in `cupRing ℓ X`. Every element of the
ring has a unique expression $\sum_j b_j\sigma_X(c_j)$ with
$c_j\in\overline{\mathbf Q}_\ell$, where $\sigma_X$ is `cupScalar`.

The same family works for every separated finite type $K$-scheme $Y$.
Let $p:Z\to X$ and $q:Z\to Y$ exhibit $Z$ as their product over $K$,
with $Z$ also separated of finite type. Then

$$
 (y_j)_{j\in I} \longmapsto \sum_j p^*(b_j) q^*(y_j)
$$

is a bijection from the product of $I$ copies of `cupRing ℓ Y` to
`cupRing ℓ Z`. The order of the factors is fixed by the shifted
composition convention of `cupRing`.

This is a basis formulation of the Künneth argument for the action on
cohomology in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§7.4–7.5, particularly the projective case in Proposition 7.5.1
(printed p. 122). It uses a decomposition of the direct image of the
constant unit on $X$ into shifts at the point. Proper base change
transports this decomposition to $Y$. The expansion uses the actual ring
pullbacks so that coefficients of a class pulled back along an action
can be compared by multiplication in the product ring.
