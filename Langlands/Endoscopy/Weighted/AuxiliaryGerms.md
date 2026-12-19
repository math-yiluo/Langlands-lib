# Ordinary germs and translated auxiliary lifts

`AuxiliaryGermsStatement` separates the behavior of a lift on tests
from the commutation of ordinary germs on distributions. Its purpose is
to obtain the local comparisons for II.4.5 of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, pp. 304–305.
The auxiliary integrals are those of II.4.2–3, pp. 301–304. The
criterion uses local duals as in I.5.1, pp. 119–120 and I.5.4,
pp. 129–130, and the finite test argument of II.2.1–2, pp. 259–262.

## A single translated lift

Let $c$ be a stable class, $x$ a central element and $L_x$ the translated
lift `D.atCenter x`. Write $q$ for the stable class map, $p$ for the
auxiliary class map, $d$ for the map on classes for this translate and
$V$ for the locus of regular inputs used in the comparison.
`Auxiliary.LocalLift` requires continuity of $d$ at $c$. For nearby
indices $j$ in $V$, $L_x$ takes the evaluation at $j$ into the span of
regular evaluations over $d(q(j))$. For every auxiliary test $f$ there
must be a stable test $h$ such that
$$
 (L_x\tau)(f)=\tau(h)
$$
for all distributions in the local stable dual at $c$ and for nearby
regular evaluations in $V$. The neighborhood can depend on $f$.

`LiftGermTransportStatement` assumes detection by $V$ and finite
dimension of the auxiliary local test quotient at $d(c)$. It asserts
local support of the lift, control by nearby regular spans and equality
of the two compositions with the diagonal germs on a neighborhood
independent of the test. Indeed a test vanishing near $d(c)$ gives an
$h$ vanishing on nearby regular inputs in $V$. Detection gives vanishing
on the stable local dual. For general $f$, testwise germ agreement and
the lift identity compare the two compositions on $f$. Both values lie
in the auxiliary local dual, so finitely many tests suffice.

## From one lift to all nodes

`AuxiliarySlices` combines this condition for the translates with the
height criterion of `CentralSupport`, the finite orbit presentation of
`OrbitalSupport` and the quotient integrals of `EquisingularSlices`.
`AuxiliaryExpansionStatement` asks for `LiftGerms.Expands` with vanishing
higher terms for any specified diagonal germ on the stable side. The
common central cosets come from the height criterion at the singleton
$\{c\}$. The ordinary comparison in each coset uses the integral over
the Levi quotient, derived from the equisingular case of II.1.2,
pp. 185–186, with the diagonal simplification of II.2.3(1), p. 263.

`ClassGermStatement` asks for `InducedClasses.Germs` under the resulting
`Slices` conditions at each equisingular support. The ordinary subgroup
in the integral presentation must be the given Levi. The dense ambient
regular locus supplies detection. The same stable germ is used for all
nodes of the distribution tower. The assertions are conditional on
these local lift, geometric, support and integration hypotheses. They do
not verify them for unramified endoscopic data.
