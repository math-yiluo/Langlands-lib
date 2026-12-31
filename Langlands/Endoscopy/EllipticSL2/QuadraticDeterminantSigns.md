# Local orbit signs from the adelic determinant character

Fix a number field $K$ and a nonsquare $d\in K$. At a finite place $v$, `finiteCoordinates` applies Mathlib's base change for quadratic algebras and removes the zero linear coefficient. This gives a $K_v$-algebra identification
$$K_v\otimes_K K(\sqrt d)\simeq K_v[X]/(X^2-d_v),$$
where $d_v$ is `FiniteSheets.radicand v d`. Invariance of the algebra norm under this equivalence identifies the two norm subgroups in `finiteNorm_range`. The kernel calculation `finiteLabel_one_iff` works even at split places.

For nonsquare $d_v$, `sign_finiteLabel` identifies the sign of the one-place determinant class with `normSign` in the local quadratic field. Both are $+1$ on norms and $-1$ elsewhere by `QuadraticDeterminantComponents`. The local class theorem `classes_finite` uses `localStatement` with the topological data of the finite completion.

At the real places selected by $r$ where each real radicand is nonsquare, `realLabel` uses the real completion equivalence. The sign on any positive determinant is $+1$ since a positive real number is a square and the global character squares to one. Its value on $-1$ was calculated using ramification. Applying the real part of `localStatement` now gives `sign_realLabel` for every real unit.

At either kind of nonsplit place let $z$ be a norm-one element with nonzero imaginary coordinate and $\delta$ an $\mathrm{SL}_2$ matrix with the same trace as its embedded image $\gamma$. For every $g\in\mathrm{GL}_2$ satisfying $g\gamma g^{-1}=\delta$, `finite_conjugator` and `real_conjugator` give
$$\operatorname{sign}([\det g]_v)=\operatorname{classSign}(z,\delta).$$
Here the brackets insert the determinant at just the given place. These formulas follow by applying the determinant part of `LocalClasses`. They connect the Library's adelic stabilization character with the local orbit weights in elliptic transfer.
