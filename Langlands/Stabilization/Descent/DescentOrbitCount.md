# Counting signed roots at saturation

`DescentOrbitCountStatement` concerns a realized geometric row and a
valid cycle of a second component $i$ with a simultaneous numbering at
$a>0$. It assumes `Cycle.ReturnBounds` for that cycle, the lower
bounds `EnoughRoots` for the signed roots of
this component and `Reduction.Saturated` at the same kind and the
ambient simply connected dimension. It concludes `FullConfiguration`
for the whole row.

This is a counting formulation of the fullness needed in the equality
argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.6.1, pp. 378–379 and III.6.2, p. 382. Saturation
exhausts the dimension, puts all cycles in one Galois orbit, and gives
period one for the cycle and a full rank configuration. The possible
foldings exclude the even path. The absence of double restrictions
on the factor extends by Galois to all roots, ruling out half
restrictions as well. The scale $b$ counts the
absolute twist orbit of each signed first root, and distinct signed
indices give disjoint orbits by `Row.Realized.left_inj`.

Weighting the two root counts by their orbit lengths gives at least
$2n(2n-1)$ absolute roots for $C_n$ in $A_{2n-1}$ and $2n(n+1)$ for
$B_n$ in $D_{n+1}$. In rank two the full odd path has twelve roots and
either name is allowed. In $E_6$ and triality $D_4$ the corresponding
lower bounds are $72$ and $24$. The root count is the dimension minus
the absolute rank. Comparing these numbers on the chosen factor and
transporting by Galois accounts for the entire ambient root system.
The signed count hypotheses concern the selected triple alone.
