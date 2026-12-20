# Local tests with the auxiliary central character

`Stable.bump` constructs a test in the [auxiliary test space](Stable.md)
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.2.1, pp. 27–28. Given any lift $p$ and an open neighborhood $U$ of its
projection, the test has value one at $p$ and projects its nonzero locus
into $U$. This is a statement about values of tests. Nonvanishing of an
orbital integral requires a further argument.

Let $i$ denote the map from the central torus on rational points. For an
open subgroup $K$ upstairs, `Auxiliary.patch` is zero off $i(C(F))K$ and
has value $\chi(c)^{-1}$ at $i(c)k$ for $k\in K$ provided $\chi$ is
trivial on $i^{-1}(K)$. Indeed two such decompositions give central
coordinates differing by an element of this preimage. The formula yields
left equivariance under the inverse character and right invariance under
$K$, hence local constancy.

To find $K$, `Stable.smallSubgroup` uses the closed embedding on rational
points. The inverse image of an open identity neighborhood upstairs can
be chosen to be the set where $|\chi(c)-1|<1/2$. Van Dantzig's theorem
gives a compact open subgroup inside the neighborhood. For any central
element mapping into that subgroup all nonnegative powers of its character
value lie in the indicated disk, forcing the value to be one.

Shrink the subgroup once more so that $Kp$ projects into $U$. Evaluating
the patch at $yp^{-1}$ gives the required test at $y$. The kernel identity
for the projection shows that the projected support lies in the compact
image of $Kp$, as required even for a noncompact central torus.
