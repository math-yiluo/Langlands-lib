# Projecting an isometry domain to a plane orbit

Let $D$ be a finite dimensional rational algebra with involution $\theta$.
Use the pairing `extendedFramePair` on $D^I\times D\times D$ for a finite
set $I$ and coefficients $c$. Write $G$ for the product of its isometry
groups over the reals and the finite adeles. For $b\in D$ let $K$ be the
product of the stabilizers of the extended vector $v=(0,1,-\theta b)$.

`planeProjection` is the orbit map $p(g)=g^{-1}v$ on $G$. Its fibers are
left translates of the form $Kg$. In the ambient group, the image of
`planeDiagonal` equals the diagonal image of the rational stabilizer by
`map_planeDiagonal`. This follows from `comap_planeIsometryDiagonal` and
injectivity of the rational vector embedding. The ambient rational diagonal
is discrete by `isDiscrete_planeIsometryDiagonal`, hence so is the subgroup
in $K$. The module `LeftCosetFundamentalDomain` gives a strict Borel
fundamental domain for each. The ambient domain has nonzero Haar measure.
Local compactness follows from `pairingIsometry_locallyCompactSpace` and
continuity of the bilinear pairing. Point stabilizers are closed by
continuity of evaluation.

For two-sided Haar measures $\mu,\kappa$ on $G,K$ and an s-finite
invariant vector measure $\xi$ concentrated on the orbit, `planeOrbitProduct`
applies `IsOrbitRectangle.orbitProduct`. It assumes a measurable rectangle
of positive finite ambient mass whose mass equals the product of the
corresponding stabilizer and vector masses. The orbit properties above
then give the product integration formula.

Given this formula, `planeProjection_map_restrict` applies
`IsOrbitProduct.map_restrict` to any strict measurable domain in $G$ for
the rational stabilizer. The pushforward along $p$ is $\xi$ scaled by the
$\kappa$-mass of the fundamental domain in $K$. This result allows infinite
stabilizer mass.
