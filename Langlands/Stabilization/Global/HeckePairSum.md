# Summing selected twisted terms at a fixed radius

Arthur, *The endoscopic classification of representations*, §3.2,
(3.2.3), uses $I_{\mathrm{disc},t}$. In Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1–3,
the spectral decomposition retains the infinitesimal character $\nu$
and the outside spherical character $c^V$.

`HeckeLevi.PairTrace` states the input from the identification of the
selected terms on a fixed test. The same function occurs on the
Hecke and compact adelic sides, with the unit off the admissible
level $V$. The local levels agree. Each joint label is represented by
an outside character giving the same `heckeLabel`, including its
values on the away group. For each such pair the normalized
height-zero coefficient, including the proper Levi terms, equals the
trace on the corresponding part of the semi-finite family. Parts
outside this list vanish on the test.

`HeckePairSumStatement` takes the fixed-radius, regrouping, unit sum
and level sum statements as hypotheses. Given `PairTrace` and the
fixed-radius trace formula inputs `AtRadius`, it identifies three
expressions. The selected coefficients summed over pairs of radius
$t$, the iterated sum over $\nu$ of size $t$ with inner sum over
$c^V$, and the invariant distribution applied to the test all give
`HeckeRegroup.piece`. Both sums are specified by `HasSum`. This is
the invariant side of the comparison before endoscopic transfer.
