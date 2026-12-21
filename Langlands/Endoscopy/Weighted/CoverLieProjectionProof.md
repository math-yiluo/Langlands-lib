# Projection to the simply connected derived cover

`RationalLie.coverLieProjection` proves `RationalLie.CoverLieProjectionStatement`.
This is the central decomposition and hyperspecial test used in the setting
of Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009),
§4.4, pp. 144–145. The proof assumes the two compatible reductive models
and the Waldspurger group bound on the ambient group $G$ as in the statement.

Write $i:H\to G$ for the map from the simply connected cover of the derived
group and $f=di$. The generic fibre of the model $M$ gives connected
reductivity of $G$. By `CoverLieSplitting`, $f$ is injective and its image
is complementary to the Lie centre. `LinearMap.linearProjOfIsCompl`
therefore gives an $F$-linear map $p$ back to the Lie algebra of $H$ with
$pf=1$ and kernel the centre. Skew symmetry identifies membership in this
kernel with vanishing of all brackets $[X,Z]$.

For each $g\in G(F)$, `CoverDifferential.properties` expresses
$\operatorname{Ad}(g)X-X$ as $fY$. Linearity and $pf=1$ now give
$$
\operatorname{Ad}(g)X-fp(\operatorname{Ad}(g)X)=X-fpX.
$$
Finally $p(X-fpX)=0$, so $X-fpX$ is central. For topologically nilpotent
$X$, apply `CoverDifferential.lattice_iff` to $X$ and $pX$. That result
compares their brackets on $G$, transfers the exponential radius to $H$
via the adjoint spectrum, and uses the inverse image condition on integral
points to detect the Lie lattice upstairs. The extension of $i$ to the
models carries integral tangents back down. This gives exactly
$X\in\operatorname{lattice}(M)\iff pX\in\operatorname{lattice}(N)$.
