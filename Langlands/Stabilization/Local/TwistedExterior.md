# The exterior identity on a twisted Levi

`Twisted.TwistedExteriorStatement` isolates the support argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.4(4)–(5), pp. 976–977. It uses the compact recursion of
VIII.1.9(2), pp. 954–955, and the endoscopic sum of VIII.3.9, p. 969.
This is a conditional deduction on the rational charts of `TwistedLinks`.

`Conjugators B` uses the opposite group so that $x^{-1} p x$ acts on the
left. For a singleton $\{p\}$, disjointness from the saturation of a compact
set means that the whole rational twisted conjugacy class misses the set.
On a stable datum, `StableSupport` reads support on the base of the auxiliary
projection. A test vanishing above the chosen set must pair to zero.

`CompactControl` asks for compact support modulo conjugacy of each weighted
row $J$ and each individual compact endoscopic form. It also requires a
presentation of each common regular evaluation by stable distributions
whose chosen supports match the point, and a bound on the matching
relation. Points matching the saturation of a compact set must lie in the
saturation of some compact set on the source Levi. The existence of the
presentations, the support estimates and the geometric meaning of the
specified relation remain inputs.

`ExteriorLaws` collects the link and support statements. For each ambient
test class $f$ there is a single compact set on the Levi outside whose
saturation both compact forms vanish at every common regular point.
The image of that set under the invariant parameter is compact. Off this
image, the two links give the `Epsilon.Away` identity on the indicated test
subspace,

$$
(I^{\mathcal E}-I)(p,f)
= I^{\widetilde M}(p,({}^c\theta-{}^c\theta^{\mathcal E})f).
$$

The order of subtraction follows `TwistedLinks` and `WeightedDifference`
by moving the lower ordinary and endoscopic terms across the equality.
