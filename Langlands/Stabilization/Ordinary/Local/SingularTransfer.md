# Determining singular transfer from regular rows

`Langlands.Stabilization.Ordinary.Local.SingularTransferStatement` is a
finite local calculation for the change of distributions in Arthur,
*A stable trace formula I. General expansions*, §6, p. 83, (6.1)
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`).
The argument uses the diagonal Shalika expansions as in *A stable trace
formula III. Proof of the main theorems*, §3, pp. 33 and 37–38
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
The characterization by the regular rows is derived here.

## The two local spaces

Use [orbital quotients](../../../Endoscopy/Weighted/OrbitalGerm.md) `A.Q`
and `B.Q` on the ordinary and auxiliary stable sides. The linear map
$T:A.Q\to B.Q$ transfers tests according to the prescribed regular rows
$m(y,i)$ on `m.regular`. The rows include all discriminant and measure
factors in the coordinates of the given orbital evaluations. The dual map
is complex linear. There is no conjugation or additional volume multiplier.

Take filters `F` on the ordinary regular arguments and `H` on the stable
regular arguments near the supports in question. The source filter must
allow all contributing rational classes. `RowsNear` requires that the
support of a regular row eventually lies in each prescribed source
neighbourhood. `Detects` requires that vanishing on the chosen regular
locus near the stable support implies vanishing in the stable local
quotient. Both local duals have finite bases, denoted by $b_j$ and $d_k$.
In particular, $d_k$ belongs to the stable dual on the auxiliary group.
Its transfer is a distribution on the ordinary group. No identification
of the stable basis with the full endoscopic basis is needed.

## Singular rows

Write $g_j(i)$ and $h_k(y)$ for the two families of
[Shalika coordinates](ShalikaCoordinates.md). Then `MatchesGermRows`
requires the equality

$$
 \sum_{i\in\operatorname{supp}m(y,-)}m(y,i)g_j(i)
   =\sum_k h_k(y)\Delta(k,j)
$$

for all $j$ at all sufficiently close $y$ in the prescribed regular
locus. There is exactly one such matrix. The condition is equivalent to

$$
 T^\vee d_k=\sum_j \Delta(k,j)b_j\qquad\text{for every } k.
$$

Thus these are the coefficients in the direction from a transferred
stable distribution to ordinary basis vectors, as used to evaluate a
linear form in (6.1). The assertion works for each transfer separately.
It does not assert that the resulting distributions from several data
are independent, that the matching transfer exists, or that these
finite bases account for distributions of arbitrary differential order
at the archimedean places. It uses neither weighted stabilization nor a
global comparison.
