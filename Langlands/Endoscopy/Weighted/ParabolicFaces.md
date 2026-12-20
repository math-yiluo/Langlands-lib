# Equisingular descent by parabolic faces

`ParabolicFacesStatement` concerns the equisingular rows in the calculation
of the unit identity in Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.4.1 (1), pp. 300–301. It combines the weight
descent used in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.3, pp. 142–144, with integration along a parabolic. The parabolic test
normalization is that of Waldspurger, *La formule des traces locale tordue*,
§5.4, p. 125, as in `UnitParabolic`.

## One orbit

For a form `J`, a point $p$ and a closed subgroup $Z$ fixing it, `UnitOrbit`
uses `OrbitMeasure` for the specified Haar measure of `J`. At weight $v$
on $Z\backslash G$ its value is

$$
 c\int_{Z\backslash G}\omega(g)1_{\widetilde K}(g^{-1}pg)v(Zg)\,d\dot g.
$$

The integrand is zero by convention if $\omega$ is nontrivial on $Z$.
The scalar $c$ allows for the discriminant and the normalization of the
orbital generator. `Represents` asks for the orbital formula of a distribution
on every Schwartz–Bruhat test. `OrbitUnitStatement` specializes it to `J.r`.

`FaceIntegralStatement` identifies this value with the corresponding Levi
value of weight $w$ under `IsFace` and integrability of the ambient density.
The chart identifies the points, the subgroups with their Haar measures and
the characters. Its hypotheses include $v(Zi(m)uk)=w(Z_M m)$, triviality
of the character on $U$ and the compact subgroup, and the pushforward law
with absolute Jacobian $a$ for the commutator on $U$. The scales satisfy
$c_G=c_M\,\mathrm{root}(p_M)\,a$. These factors account for the commutator
change of variables and the normalization of the parabolic test. In the
coordinates of `ParabolicChart.quotientMeasure` the face weight can be held
fixed throughout the inner integration. The unit has normalized constant
term the Levi unit by `ParabolicUnitStatement`.

## The weight and the orbital row

For $B\le R\le H$ write $a=\mathfrak a_B$, $b=\mathfrak a_R$ and
$z=\mathfrak a_H$. `FaceHeights` requires a single root arrangement with
center $z$ and flats under $a$ exactly those of the interval $[B,H]$.
It supplies two systems of heights on a common parameter space. Negative
heights form positive orthogonal sets, and the heights at $R$ are projections
of those at $B$ in the sense of `HeightsUnder`. A transverse displacement
selects the face $Q_T$ at each contributing flat $\mathfrak a_T$.

`FaceWeightStatement` writes the spectral weight at $R$ as a sum of spectral
weights for the Levi roots at these faces, using the heights on the chambers
$Q_T\cup S$. This is `twistedWeight_eq_sum_descent` in `CentralizerDescent`
with the same root arrangement for the two heights. The coefficient is
`D.dFrom B H R T` of `LeviRegrouping`. Indeed the orthogonal complement of
$\mathfrak a_M^B$ inside $\mathfrak a_M^R$ is $a\cap b^\perp$, and the
same identification applies to $T$ and $H$.

`orbitRows` consists of pairs of distributions with a common ambient orbital
formula and compatible Levi orbital formulas for all nonzero determinants.
Only the contributing face densities must be integrable. `OrbitRowStatement`
asserts on the complex span of these pairs that

$$
 J_R^H(\gamma_R,1_{\widetilde K_H})=
 \sum_T d_B^H(R,T) J_B^T(\gamma_B,1_{\widetilde K_T}).
$$

Here the ordinary forms are supplied as `J` and `K T`. The statement keeps
the realization of the height systems, the Jacobian, the orbit formulas and
the membership of shifted pairs in this span as hypotheses. It does not
assert descent for singular orbits by itself.
