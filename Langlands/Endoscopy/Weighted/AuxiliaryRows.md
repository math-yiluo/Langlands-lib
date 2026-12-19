# Translating a single auxiliary matching

`AuxiliaryRowsStatement` gives a sufficient condition for the two uses
of an auxiliary lift in the weighted comparison. One concerns local
orbital germs at equisingular support. The other concerns the lift of a
central shift at arbitrary finite support. The source of these questions
is Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.2–5, pp. 301–305, and II.4.6–8, pp. 306 ff. The matching
criterion here is a derived formulation using `SimultaneousTransfer`.

## Local and global support

Use $B$ for the stable test presentation, $A$ for the auxiliary one,
$q,p$ for their respective class maps, and $V$ for the dense locus
used for the regular comparison. `AuxiliaryRows` specifies a matching
whose regular set contains $V$ and a test transfer $T$ from $A$ to $B$.
At $j$ the matching row is supported over $d(q(j))$ for a continuous
class map $d$. The lift agrees with the transpose $T^*$ on the geometric
dual of $B$. Each auxiliary central translation agrees on the geometric
dual of $A$ with the transpose of an orbital test translation $z_x$,
acting on classes by a continuous map $s_x$.

`AuxiliaryTransportStatement` assumes continuity of $q$ and of the
regular values of each stable test. It asserts that the lift sends the
local dual at $c$ into that at $d(c)$. Indeed a test vanishing near
$d(c)$ transfers to one vanishing on nearby indices in $V$, hence near
$c$ by density. Passing to the sum of local duals allows application of
the given translation formula. For every $x$ the translated lift on
geometric distributions is thus $z_x^* T^*$ and is geometric. The
statement also gives `Auxiliary.LocalLift` at every $c$ with class map
$s_x\circ d$. The representative of a test $f$ is $T(z_x f)$ and the
translated matching row gives the required regular span. In this
argument the evaluation at $j$ itself belongs to the local dual at
$q(j)$ by the definition of `classFilter`.

## Central shifts

Let $b_t$ denote the stable shift for a torus parameter $t$. Its action
on classes is continuous for each $t$ and tends pointwise to the
identity as $t$ tends to one. `AuxiliaryMotion` supplies an auxiliary
shift $a_t$, the regular row relation `TranslatedRows` with multiplier
one near the identity, and commutation of $a_t$ with $z_x$ on raw tests
near the identity for each fixed $x$. It includes an ordinary descent
diagram satisfying `WeightedDescent.Realizes` for $a_t$ and the
coordinate radius, with span containing all distributions of finite
orbital support in the auxiliary presentation.

`AuxiliaryShiftStatement` puts every translated lift of a geometric
$\delta$ in this span. It asserts, for each $x$ and all sufficiently
small shifts,
$$
  D.\mathrm{atCenter}(x)(b_t^*\delta)
   = a_t^* D.\mathrm{atCenter}(x)(\delta).
$$
The translated stable distribution is still geometric. The row relation
and density give $T^* b_t^*=a_t^* T^*$, and the raw commutation descends
to quotient tests. The further conclusion `Auxiliary.ShiftData` uses the
uniform central cosets of `CentralSupport` for the original and shifted
distributions. The character in the central average is unchanged.

These implications are conditional. In particular they do not construct
a global lift by test transfer, establish the height conditions, or
prove the ordinary deformation estimate for a given auxiliary space.
