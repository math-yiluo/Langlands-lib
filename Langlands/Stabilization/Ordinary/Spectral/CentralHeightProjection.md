# Projected heights and compactness on central cosets

In Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.2.2, p. 958, the compactness assertion before the
output integral uses compatibility with ambient height multipliers
(VIII.1.6(3), p. 948). The input is a compact lift as on p. 957. This
module derives a support criterion for the ordinary local construction.
It treats the projection of Levi heights to ambient heights separately
from the quotient by the central periods.

Let $E,D$ be the ambient and Levi height charts on $G,M$ respectively.
Write $e,d$ for their linear parts. `CentralHeightProjection` records a
projection $p$ from Levi to ambient heights and a continuous surjection
$r:C\to Z$ between the given subgroups. Its assumptions are
$$
p(x+d(r(c)))=p(x)+e(c),\qquad
\{c\in C:e(c)=a\}\text{ is compact for each }a.
$$
The intended subgroups are the two copies of a common central subgroup.
Only their stated relations to the charts enter these support results.

`compact_target` proves compactness of every fibre of $d$ on $Z$. The
fibre over $b$ is closed in $Z$ by local constancy. By surjectivity it
lies in the image under $r$ of the compact set of solutions of
$p(0)+e(c)=p(b)$. For any fixed $x$ and ambient height $a$, the possible
$y$ in the central coset of $x$ with $p(y)=a$ are images of solutions of
$p(x)+e(c)=a$ under $c\mapsto x+d(r(c))$. This map is locally constant,
so its image on the compact solution set is finite. Taking a finite union
gives `finite_on_coset`. The argument allows multiple points above $a$.

`mem_cosetClasses` starts from an almost compact orbital class which
vanishes outside finitely many projected heights. It applies
`exists_representative_ambientHeight` to impose the support condition on
a representative. On each central coset the preceding finiteness result
allows a cutoff to finitely many Levi heights. By almost compactness this
gives a compact test agreeing on that coset.

Finally, let a linear operator from compact ambient tests to almost compact
Levi classes respect height multipliers in the sense of
`LeviChart.AlmostHeight`. If the projected height of an orbit lies outside
the height image of the support of $f$, cutting at that projected height
kills $f$ and hence the output value on this orbit. The height image is
finite. `mem_of_height` and `mem_cosetClasses_of_almostHeight` therefore
place the output in `cosetClasses`. `CentralHeightProjection.restrict`
uses this fact to give the operator that codomain. Translation of orbital
values and estimates of character coefficients require separate arguments.
