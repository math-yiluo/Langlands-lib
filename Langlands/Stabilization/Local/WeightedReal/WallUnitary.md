# The normalized wall operator in a fixed Hilbert picture

`WallUnitaryStatement` concerns one Weyl lift $w$ from $P$ to $Q$, an
irreducible unitary representation $\sigma$ of the zero Levi and a nonzero
wall direction $H$ in the split part of $P$. Fix a pair of continuations
on the two Weyl quotients, with their measures, a `WallSpectrum` and the
two `HeightAlong` conditions. Assume `Wall.NormalizedPair` for smooth
operators $U,V$. This hypothesis includes the regularizations of the two
scaled saturated families, norm preservation on the imaginary wall and
inverse identities. The regularizations use the forward and backward
factors of the spectrum. The statement concerns the consequences of these
hypotheses and does not assert their existence for every lift.

Fix Hilbert pictures at $x$ and $w(x)$. There is a single family $N(s)$ of
unitary equivalences between them indexed by $s\in\mathbb R$. It commutes
with the compact actions. Whenever $\nu(H)=is$, its value on every embedded
smooth section is obtained by flat transport, application of $U(\nu)$ and
transport back to the target picture. Its inverse has the corresponding
formula with $V(w\nu)$ under the canonical identification of the twice
transported representation. In particular the parameter dependence in
these pictures is through the wall coordinate alone, also at the exceptional
points where the original scalar and operator might cancel singularities.

For each compact-finite Hilbert input $a$, $N(s)a$ is real analytic. More
precisely it is the restriction at $z=is$ of the output on one fixed
compact-finite smooth representative of $a$ along $z\mapsto z d$, where
$d$ is `wallDirection` and $d(H)=1$. The latter function is holomorphic in
Hilbert norm on the inverse image of the regular set of `forwardFamily`.

This is an internal step toward the dependence on rank-one coordinates
used by `TraceChambers.RankOneTransitions` for weighted characters. The
operator context is Arthur, *On the Fourier transforms of weighted orbital
integrals*, §2, pp. 171–172. The precise hypotheses on smooth operators
and the choice of wall factors are those of `ArchimedeanWallNormalization`.
