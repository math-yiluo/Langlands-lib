# Compactness of regular roots and smooth kernel construction

`kpArchRegularPower` proves `KPArchRegularPowerStatement`.

## One completion

`kpArchRegularPowerCompactness` adapts the proof of
`kpRegularPowerCompactness` in `KPRegularPowerCompactness` to a normed
field with compact closed balls. For a matrix $X$ whose power $Z=X^n$
is in the compact set $C$, put $Y=tX$. Take $t=1$ when the entries of $X$
have norm at most one and otherwise take the inverse of an entry of
maximal norm. Then $t$ and the entries of $Y$ are in the closed unit ball,
and either $t=1$ or some entry of $Y$ equals one.

In the product of these balls and $C$, impose this last alternative and
the equations $ZY=YZ$ and $Y^n=t^nZ$. All conditions are closed. At
$t=0$, the commuting nilpotent lemma of `KPRegularPowerCompactness` would
give $Y=0$ by separability of the characteristic polynomial of $Z$. This
contradicts the alternative. Hence $(t,Y,Z)\mapsto t^{-1}Y$ is continuous
on the compact parameter set. Its image is exactly the set of underlying
matrices of the roots, since a matrix with invertible positive power is
invertible. The units inclusion is an embedding by continuity of matrix
inversion at invertible matrices, as in `BaseChange.isEmbedding_generalLinear_val`.

## All infinite places

Each completion is a finite-dimensional real normed space, so its closed
balls are compact. Apply the preceding result to each projected compact
set. The original root set is closed by continuity of the power map and
is contained in the image under the inverse of `infiniteCoordinates` of
the product of the compact local root sets. Hence it is compact, and it
contains the closure of the support of the given function.

Outside the root set the zero function is a smooth local representative.
Inside, use the supplied representatives. Pull each local equality back
through the mixed coordinates and apply locality of manifold smoothness.
This constructs the required `SmoothCompactKernel`.
