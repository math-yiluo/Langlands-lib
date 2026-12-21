# The contracting radical in a rational twisted parabolic

`DynamicRadicalStatement` gives two criteria for the hypotheses of
`RadicalBound` in the rational point topology. They are derived for the
compact support problem in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.2, pp. 185–186 and the equisingular
comparison in II.4.5, pp. 304–305. The criteria use the dynamic parabolic
construction of `GroupScheme.Rational.PointDecomposition` and the uniform
contraction in `BruhatTits.Unipotent.CocharacterContraction`. This module
states the criteria and contains no proof.

## Cocharacter and twisted chart

Let $G$ be affine over a nonarchimedean local field $F$ and let $\chi$ be
an $F$-cocharacter. Write $M$ and $N$ for the rational points of its
dynamic centralizer and unipotent subgroup. In a topological twisted space
$B$ for $G(F)$ choose an origin $b$ such that $\operatorname{ad}(b)$ comes
from an algebraic automorphism $\theta$ fixing $\chi$. Let $e:Y\simeq M$
be a homeomorphism and set $i(y)=e(y)b$.

`DynamicContractionStatement` asks for $a\in F^\times$ with $a^r\to 0$
such that $t=\chi(a)$ satisfies `ContractingRadical B i N t`. Thus $N$ is
closed, $(y,n)\mapsto n i(y)$ is a closed embedding, conjugation by $i(y)$
preserves $N$, and $t$ centralizes each $i(y)$ and normalizes $N$. The
conjugations by $t^r$ tend to the identity element uniformly on compact
subsets of $N$. The chart uses the parabolic product in the order $n m$.
Inverting both coordinates and the product converts the usual $m n$
coordinates to this order.

## Isolation at a class

`DynamicIsolationStatement` also assumes characteristic zero and that $G$
is locally of finite type. Here $B$ can be any twisted space, $i:Y\to X$
any map to its points and $\pi:Y\to C$ any class map. For each $y$ over
$c$ assume there is an algebraic automorphism $\sigma$ whose connected
fixed group is contained in the dynamic Levi in the sense of `Equisingular`
and whose action fixes every element of the point centralizer of $i(y)$.
Then the intersection of this centralizer with $N$ is trivial near one,
with the neighborhood allowed to depend on $y$.

The geometric reason is that the neutral component of the smooth fixed
group is open on rational points and $M\cap N=\{1\}$. Applying the criterion
with a semisimple part requires verifying the fixed-point condition for the
whole fiber. Neither criterion asserts the Iwasawa decomposition needed in
`ParabolicIncidence`.
