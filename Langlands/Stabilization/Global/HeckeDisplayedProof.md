# Finite expansion of the radius forms on displayed spectral pairs

`heckeDisplayed` proves `HeckeDisplayedStatement` from its stated hypotheses.
Apply the given `HeckeBiInvariantStatement` to the full Hecke space `X.D.space`
with the function-preserving map $e$. This gives linear forms $L_t$ equal to
`HeckeRegroup.piece` on the image of $e$ and forms $P_{V,\nu,c}$ equal to the
corresponding partial traces. In particular the choice of $L_t$ is independent
of the level and display.

Fix a level $V$, a display $U$ and a radius $t$. The inclusion `U.contains`
ensures that $V$ contains the ramified places. For a level test $f$, the
chart identifies the outside compact groups via `C.level`, so
`HeckeConvolution.left_fixed` gives left invariance of $e(\mathrm{includeLevel}\ f)$.
The unordered summation clause for the pair forms now gives their sum over
the full shell times the spherical characters as $L_t(\mathrm{includeLevel}\ f)$
whenever that family is summable.

`HeckeDisplayed.at_shell` uses the supplied uniform support result to obtain
this summability. The omitted pairs have zero trace, so restricting to the
displayed pairs preserves the sum. The resulting linear map has the partial
traces as coordinates and a common finite support bound for each Hecke bound.
The same lemma applies the supplied convolution law to the realizing families
of $U$ to obtain the spherical eigenvalue equation.
