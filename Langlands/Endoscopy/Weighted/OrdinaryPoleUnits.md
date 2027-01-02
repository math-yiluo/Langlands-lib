# Integral centralizer points in an ordinary chart

`LocalLieFamily.OrdinaryChart.translated_units_iff` expresses the subgroup
used by `RootInduction.countTransfer_of_translates` in terms of the
characters of the ordinary chart. It derives this test by combining
`RamifiedPoleTransport` with `PoleTorusUnits`.

Let $A$ be an ordinary chart of an integral local Lie family at an integral
regular parameter with toral representative $Z$. Assume the Levi roots are
closed under their reflections, the characteristic is prime to the Weyl
order, and the Levi discriminant has order one. Suppose the only exceptional
pair is $\pm\alpha_i$, of valuation $1/2$. Write $y$ for the chosen rational
representative and let $a$ be any rational Levi point such that
$\operatorname{Ad}(a)y$ belongs to the Levi lattice. For an unramified point
$t$ of the chart torus, extend it to the separable closure and write
$\chi_x(t)$ for the value of `A.characters x` there. Then $a A.j(t)a^{-1}$
is integral over the maximal unramified extension exactly when

$$
 \nu(\chi_x(t))=0\quad\text{for every character label }x,
 \qquad \nu(\chi_{\alpha_i}(t)-1)\geq \tfrac12.
$$

To see why the chart can be used for a different diagonalizer, let $g$ be
its chosen diagonalizer of $y$ and $d$ any diagonalizer of
$\operatorname{Ad}(a)y$ with the same coordinates $Z$. Then $g^{-1}da$
stabilizes $y$. Since `A.j` represents the full centralizer, this element
commutes with $A.j(t)$. Thus

$$
 a A.j(t)a^{-1}=d^{-1}\bigl(g A.j(t)g^{-1}\bigr)d.
$$

The chart conjugation identity identifies the middle factor with the pinned
torus point obtained from $t$ by `A.c`. The proof of `point_criterion`
extends the point to the separable closure, where model membership detects
integrality over the unramified field.

Choose the diagonalizer $d=u(s)k$ from `RamifiedDiagonalization.poleForm`.
Its right factor $k$ is integral and cancels from the membership test.
The existence of an exceptional root and the Weyl order hypothesis imply
odd characteristic. The pole criterion now applies to the pinned torus.
Pulling characters back by `A.c` gives precisely the ordinary chart labels.
The chosen positive root in the pole form has nonzero valuation, so the
one-pair hypothesis identifies its label with $\alpha_i$ or $-\alpha_i$.
For a unit $v$, the identity $(v^{-1}-1)v=-(v-1)$ gives equal valuations
for the two orientations. This proves the test independently of the choice
of positive root and of the integral translate.
