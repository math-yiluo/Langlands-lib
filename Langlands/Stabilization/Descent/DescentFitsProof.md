# Subsystems and full orbit coverage in a twist cycle

`Langlands.Stabilization.Descent.descentFits` proves
[`DescentFitsStatement`](DescentFits.md). Fix the realized row $W$,
vertex $i$, valid cycle $D$ and positive-cost profile $k$ in the statement.
Write $H = D.R.\mathrm{host}$ and $d = D.R.\mathrm{copies}$. This $d$ is
the [index](DescentStrict.md) of the component stabilizer in the cycle
stabilizer. The proof gives `Fits k H d` before imposing saturation.

## Excluding subsystems

`descentFits_of` takes a [simultaneous numbering](DescentNumbering.md)
of the component at a positive rational scale $a$. The
[first-return bounds](DescentReturn.md) for $D$ and that numbering give
[the folding restrictions](DescentFold.md) `FoldLimits`. In
`fits_of_limits`, the numbering equivalence identifies the number of
vertices with the size $n$ of the first Cartan matrix. The resulting
rank bound on $dn$ supplies the inequalities in the constructors of
[`Fits`](DescentRank.md). The identity profile has no such numbering.

The other restrictions distinguish the orientations. A host $A_{2m-1}$
requires even pairings between first simple roots at scale $a$. Hosts
$A_{2m}$ and $D_m$ with involution require them at $2a$. The lemma
`notEven` transports a Cartan entry $-1$ at two vertices of the required
scale through the numbering, contradicting evenness. The ratio condition
in `FoldLimits` identifies triality with the $G_2$ profile. These tests
leave the following hosts, subject to the rank bound.

| Profile | Indices witnessing $-1$ and their common scale | Remaining hosts |
| --- | --- | --- |
| `BC 2` or `CB 2` | No equal-scale pair is needed | $A_{2m}$, $A_{2m-1}$, $D_m$ with involution, $E_6$ |
| `BC n`, $n\ge 3$ | $(0,1)$ at $a$ | $A_{2m}$, $D_m$ with involution, $E_6$ |
| `CB n`, $n\ge 3$ | $(0,1)$ at $2a$ | $A_{2m-1}$, $E_6$ |
| `F4` | $(0,1)$ at $a$ and $(2,3)$ at $2a$ | $E_6$ |
| `G2` | The ratio determines the host | $D_4$ with triality |

The numerical constructor `Fits.oddB` permits all $n\ge 2$. The proof
uses it only in `rankTwoFits`, which treats `BC 2`. The constructor
`Fits.rankTwo` recovers `CB 2` for the same $H$ and $d$. For $F_4$ and
$G_2$ the bounds are $4d\le 4$ and $2d\le 2$ respectively. Positivity of
$d$ forces one copy in each case.

## Saturation

The [signed root counts](DescentRootCount.md) give `EnoughRoots` for the
same $i$, $k$, $a$ and numbering. The [orbit comparison](DescentOrbitCount.md)
uses these counts and the same return bounds. If `D.R.Saturated k A.X.dimSC`
holds, it gives [`FullConfiguration W`](DescentFullConfiguration.md) on the
whole row. Every absolute root has a restriction with neither a half nor
a double among the restricted roots, and is a twist iterate of
$W.\mathrm{ambient}(j)$ for some signed root $j$ of the second group.
This lift represents the corresponding root $\tau j$ of the first system,
so the first system meets every absolute twist orbit.

This is the subsystem step in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, III.6.1, pp. 376–379, with the root
coverage used in the equality argument of III.6.2, p. 382. The parity
argument above gives the additional exclusion of `BC n` for $n\ge 3$
on the odd path, where the numerical comparison on p. 379 allows that
case.
