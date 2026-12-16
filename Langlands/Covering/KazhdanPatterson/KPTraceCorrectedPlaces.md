# Simultaneous correction of outside characters

Fix an initial finite set $S_0$ of finite places containing the places where
$n$ is not a unit. In the twisted local coordinates at each remaining place
$w$, consider the restriction of the global covering character $\Omega$.
`CorrectedPlaces` specifies a finite enlargement $T$ such that $\Omega$ is
trivial on the central part of the lifted level off $T$, and a family of
`IsLevelCorrection` characters at **all** places off $S_0$. The corrections
are required to be trivial off $T$. Thus $T$ bounds the extra changes of
coordinates without removing any indices from the original outside family.

`exists_placeCorrection` applies `exists_levelCorrection` using the diagonal
cocycle formula, skew symmetry and the radical of the local Hilbert pairing.
The scalar power condition follows by the finite power identity for compatible
central characters and the unramified condition on the linear restriction.

`RealizesTensor.exists_correctedPlaces` uses `linear_unramified` to deduce
that condition from a nonzero spherical vector at each outside place of the
cuspidal realization with the given linear central character. Continuity of
$\Omega$ gives $T$ by `exists_outsideCentre`. At the finitely many additional
places use the preceding construction. Elsewhere choose the trivial character,
using `kpTrace_twisted_restriction` and `traceLocalEquiv_level` to identify
the two descriptions of the level condition. This construction leaves the
global characters fixed.
