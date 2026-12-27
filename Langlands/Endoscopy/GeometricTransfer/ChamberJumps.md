# Common Taylor expansion from single-wall estimates

Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3), pp. 122–123, use
independence of the Taylor expansion of (4) from the regular component
when the proper restrictions vanish locally. `EllipticFamily.common`
proves a sufficient analytic criterion for this step. Its wall estimate
is an additional hypothesis to verify in applications.

## Hypotheses

Use a finite family of charts and an `EllipticFamily` as in
`ChamberCuspidal`. For each elliptic piece, `EllipticPiece.Sectors`
supplies a finite arrangement in its base space and one smooth germ at
zero for every sign pattern. Along each contributing ray the coordinate
is regular and the evaluated test agrees for small positive radii with
the corresponding sector extension multiplied by the ray weight. On an
empty sector one may take the zero extension.

`Outside` designates a chart all of whose directions have zero weight
for every piece. `Bound x N t b` bounds the norms of the derivatives of
the extensions of $x$ on these charts, of orders zero through $N$ on the
closed balls of radius $t$, by $b$. For each pair of sectors meeting
at a simple wall, `Jump` requires a simple point $v$ in both closures
such that for every test $x$ and order $n$ there are $N,k$ and $C\ge0$
with

$$
t^k\|D^n f_c(tv)-D^n f_d(tv)\|\le C b
$$

for all sufficiently small positive $t$ and any nonnegative bound $b$
as above. Here $f_c,f_d$ are the two sector extensions for $x$. The
estimate concerns the full real multilinear derivatives. The choice of
$v$ allows rescaling along a wall, and $v=0$ is allowed at a simple point.

## Proof

Assume `FlatOutside x`, vanishing of all ray coefficients on directions
outside every piece. On each outside chart the open set of directions
determines every homogeneous term, so the extension is flat at zero.
`small` applies `FlatThrough.bound_ball` one order beyond the requested
power. Finiteness gives a simultaneous bound $b=t^{k+1}$ for all the
required derivatives and all outside charts once $t$ is sufficiently small.
After division by $t^k$ the difference has norm at most $Ct$.
Continuity gives equality at zero in `adjacent`.

For each order, `Walls.propagate` now gives identical derivatives at
zero in all realized sectors of the finite-dimensional base space.
`Sectors.read` uses agreement on a positive half-line to compute the
Taylor coefficients on a contributing ray. To identify the resulting
homogeneous polynomial with that of the chosen base chart,
`Sectors.common` applies the translation law at the identity Weyl element,
cancels the nonzero weight and uses analytic uniqueness on the open set
of base directions. Thus every contributing ray reads the corresponding
base polynomial at its coordinate, multiplied by its weight. This is the
`Common` hypothesis of the elliptic realization argument.
