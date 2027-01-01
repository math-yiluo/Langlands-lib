# The distinguished triple and its complement

`DescentSeparationStatement` derives the two totals of `NonstandardCorrection`
from sums over actual admissible triples. These totals implement the separation
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.9.7, pp. 931–932. The parent weight is that of VII.5.1 (5)–(6),
pp. 813–814. The numerator uses VII.5.8 (4) and the local expression of
VII.5.9, pp. 830–833.

Fix a presentation $R$ of a nonstandard triple, an auxiliary occurrence $L$
for its two groups and a remainder $Y$ in a family of presentations.
A `Diagram` uses the system, parameters and index of $L$. It gives places,
centralizers, chambers, torus data and a pair $p$ with one distinguished triple
$z_0$. It identifies the indices of $Y$ bijectively with **all** triples other
than $z_0$, even if another triple has the same projection to the ordinary data.

`Counts` requires $p$ to lie over the auxiliary exceptional parameter $x$ in
the normalized fibre, with full central Weyl subgroup, continuous Weyl actions
and finite eligible classes. The orders of the child central Weyl subgroups
are $w_j=Y.\mathrm{weight}(j)$ off $z_0$ and $w_0=|W(\mu)|$ at $z_0$.

For each parent group test $t$, `Compared` requires one comparison satisfying
the geometric and arithmetic conditions of `DescentComparison` and
`DescentCorrection`, with constant $C=L.\mathrm{constant}$. At $z_0$ the
covering and germ laws of `DescentSummand.Tests` use $R$ and the two given
tests $L.\mathrm{first}(t)$ and $L.\mathrm{second}(t)$. They need no membership
of the pair in the subspace of matching germs. Elsewhere the covering and
product laws use exactly the row $Y.\mathrm{row}(t,j)$.

Assume `DescentFibreSums.Inputs` and the statements `DescentFibreSumsStatement`,
`DescentScalarStatement` and `DescentSummandStatement`. For any proof of the
strict bound on $Y$, let $a_{1j},a_{2j}$ denote the first and second row
values and $a_{10},a_{20}$ the two chart values at the distinguished triple,
in the fixed coordinates of the presentation. The two totals are

$$
 B_i(p,t)=(w_0 |\operatorname{fix}(p)|)^{-1}
 \left(\sum_j Cw_j a_{ij} + Cw_0 a_{i0}\right),\qquad i=1,2.
$$

The invariant formula holds for every normalized pair over $x$.
The endoscopic formula, identifying the endoscopic coefficient on each test
with the fibre average of $B_2$, holds **if and only if** the parameter
endoscopic distribution at $x$ equals `DescentReciprocal.expansion` there.
This last expansion uses the reciprocal power on pp. 828–830 in place of the
positive component power of VII.3.2, p. 789. The equivalence isolates that
identification. It makes no comparison of the chart values at $z_0$.
