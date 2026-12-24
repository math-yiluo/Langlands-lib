# Compact theta on the p-adic matching rows

`PadicThetaStatement` supplies `LocalComparison.Geometry.ThetaComparison`
from the conditional geometric comparison over a p-adic field. This is
the first step of the proof of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. II, X.4.5(i), p. 1196. The relevant
geometric results are VIII.3.4–5, pp. 963–965, VIII.3.8, p. 968 and
VIII.4.3, pp. 973–974. The formulation uses `TransferChart` from
`EndoscopicAssembly` and `LinkPair` from `WeightedDifference`.

## A single height slice

Let $x$ be an almost compact orbital class in a Levi chart. For an
elliptic parameter $p$ let $a$ be a regular stable index, $h(a)$ its
height, and $c_{ai}$ the finite row of matching coefficients. The first
assertion gives the stable orbital value of the transfer on the slice
at $y$ as

$$
  1_{h(a)=y}\sum_i c_{ai} I_i(x).
$$

Here $I_i$ denotes evaluation on the ordinary orbital quotient. The
point cutoff in `HeightChart` uses values zero and one. The formula
uses the Haar coordinates of `TransferChart` on both sides, with the
transfer and index factors already in the coefficients. There is no
unit-volume or lattice covolume factor in taking a slice.

## Geometric comparison on a Levi interval

For each intermediate Levi $L$, `PadicInterval` identifies two pairs
of orbital quotients. The ambient compact input and the almost compact
output at $L$ are identified with those of `LocalComparison`. The
ordinary theta is the one given by the compact recursion. The geometric
functionals for the regular indices agree with the ordinary and
endoscopic weighted integrals in the two link formulas of `LinkPair`.
Its induction hypotheses concern the proper ambient groups and the
Levis strictly above $L$.

`ComparisonData` spells out the assumptions of `LinkPair.ComparisonStatement`.
They include compact support bounds and detection by height, a full lattice
and probability Haar measure on its real torus, symmetric roots and a
partition of unity, descent on the proper constant terms and the elliptic
trace and separation conditions of `LinkPair.Elliptic`. The comparison,
`OrbitalChart.CompactClassStatement` and `Schwartz.CuspidalSeparationStatement`
enter as explicit propositions from the p-adic compact theta theory.

`Assembly` identifies the almost compact endoscopic map with the one
realizing the family $\Phi$ in VIII.3.4. At the chosen compact input, the
coordinate of $\Phi$ at the stable orbit's own height is the value of
the projected sum `ComparisonMaps.thetaE` of X.4.4, pp. 1191–1193.
The regular rows determine stable classes. Their coefficients are the
compact coefficients under the stated reindexing. These conditions
identify the first endoscopic maps and their normalizations before any
comparison with ordinary theta.

Under these hypotheses the second assertion gives the matching equations
for all the intermediate Levis and their translates whenever the weighted
orbital integrals stabilize. It concerns the p-adic setting of VIII and
makes no assertion about the real comparison of IX.
