# From the generic orbit to bounded translates

Let $R=K[[t]]$ for a field $K$, with fraction field $F=K((t))$. Consider
Springer data on the disc with an affine group $G$ locally of finite type,
an affine acted-on scheme, and an affine invariant target. Suppose the
reference homomorphism of the centralizer family identifies the affine group
$J$ with the stabilizer of the reference section $\gamma$ on every test
scheme. Assume $J_F$ is a torus.

`SpringerDatum.GenericLocalOrbit` means that over any test scheme whose
structure map factors through the puncture, every point with invariant
$\chi(\gamma)$ becomes a translate of $\gamma$ after a smooth surjective
cover. This concerns only the generic fibre.

`Langlands.GroupScheme.Loop.GenericOrbitBoundStatement` asserts that these
hypotheses imply `HasBoundedTranslates`. Every sequence of loops with integral
inverse orbit admits a subsequence and left translations by centralizer loops
such that, for each regular function on $G$, the pole orders along the
translated subsequence have a common bound.

This criterion for the truncation argument of Ngô §3.4 separates the
geometric orbit condition from the estimates on representatives. A splitting
field makes the torus action diagonalizable. Its invariant functions can be
controlled using smooth local lifts of the extended inverse orbit.
