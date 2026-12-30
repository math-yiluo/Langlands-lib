# A compact test for the central average on specified fibres

`CentralFibreAverageStatement` is a localization lemma for the projection of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), II.1.10 (4)–(5), pp. 214–215, and its use in V.2.1 (6), pp. 496–497.
For the real auxiliary group $X$, take $N$ to be the image of the derived
group on real points and $j$ the central inclusion on real points.

More generally take a finite dimensional real Lie group $X$ with second
countable Hausdorff topology, a subgroup $N$ and a continuous map $j:Y\to X$
from a locally compact second countable Hausdorff space with a Borel measure
finite on compacts. Assume that for each compact $D$ the parameters $c$ for
which $j(c)N$ meets $D$ form a compact set. Assume also smooth separation of
an individual coset $Nx$ from a disjoint compact set by `IsFibreCutoff`.

For a smooth compact test $f$, its translates $L_cf(y)=f(j(c)y)$ and a
continuous complex weight $w$, write $g(y)=\int_Y w(c)L_cf(y)\,d\nu(c)$.
Given a compact $K$ in $X$, there is a smooth compact test $u$ equal to $g$
on $NK$. On every coset $Nx$ it equals a single real multiple of $g$ with
factor in $[0,1]$. Each continuous linear form $F$ on the compact test space
which depends only on values on $NK$ satisfies
$$ F(u)=\int_Y w(c) F(L_cf)\,d\nu(c). $$
The same $u$ works for all such forms. The fibrewise proportionality ensures
that a vanishing sum of orbital evaluations on one fibre remains zero when
$g$ is replaced by $u$.

To derive the lemma, truncate the averaging parameters to a compact
neighbourhood of all those contributing on $NK$. The partial average $v$
is a compact test. Among fibres meeting its support, the parameters that can
contribute still lie in a compact set. The parameters there outside the
interior of the truncation yield a compact set of possible test arguments
disjoint from $NK$. Multiply $v$ by a smooth fibre cutoff equal to one on
$NK$ and zero on this last compact set. Wherever the resulting test is
nonzero the truncation already gives the full average on the entire fibre.
The integral formula follows from weak integration on the compact parameter
set and the vanishing of the remaining translates on $NK$.
