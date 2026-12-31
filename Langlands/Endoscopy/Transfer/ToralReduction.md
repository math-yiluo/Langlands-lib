# Spherical matching from toral unit evaluations and elliptic comparison

Each frame in the family for `ToralOrigin`, `ToralSystem` and `ToralReductionStatement` contains a geometric datum with the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). The unit equalities remain hypotheses on the family.

`Langlands.Endoscopy.Transfer.Spherical.ToralReductionStatement` is a
conditional reduction for characteristic-zero nonarchimedean local fields.
It connects [unit matching on twisted Levi spaces](UnitLemma/Toral.md)
to [elliptic comparison](EllipticComparison.md) and
[matching for a common Satake image](Unramified.md). The motivation is
Lemaire–Mœglin–Waldspurger, [*Le lemme fondamental pour l'endoscopie tordue*](https://arxiv.org/abs/1506.03383),
§§2.8, 3.3 and 4.12, especially (5)–(11) of §4.12. The finite norm bound
and the separation hypothesis below are an internal formulation of
sufficient conditions for the argument.

## The two unit values

Fix a source level $U$ and a set of `ToralFrame U`. The fundamental lemma
premise is `Langlands.Endoscopy.Transfer.UnitLemma.ToralUnits U family`,
from `Langlands.Endoscopy.Transfer.UnitLemma.Toral`. It gives geometric
matching of the two units for every supplied frame. In the intended
application the family includes the required toral data on the relevant
Levi spaces, including the ambient space.

`ToralOrigin t l r` specifies only the values of the two linear forms
$l,r$ at one. For the frame $t$ it requires torus measures, convergence,
representatives, a geometric transfer $T_t$ of orbital quotients, and a
linear form $d$ on the stable quotient. The two values must be

$$
l(1)=d(T_t[U_t(1)]),\qquad r(1)=d([A_t^{\rm left}(1)]).
$$

Here $U_t(1)$ is the Levi source unit and $A_t^{\rm left}(1)$ is the
left action of one on the auxiliary unit. The first conclusion gives
$l(1)=r(1)$ for every such realization from the family. This uses
determination of the stable quotient by the matching rows. It requires
no comparison away from one.

## From a finite norm bound to equality

`ToralSystem` equips an `EllipticFamily` with a toral origin for each
pair of left restrictions of the usual vector $Y_i$ and the triplet
vector $X_i$. For each $i$ some finite set $s$ containing $i$ must satisfy

$$
\sum_{j\in s}\|Y_j\|^2\ \leq\ \sum_{j\in s}\|X_j\|^2 .
$$

The second conclusion is equality of the two vector families. The reason
the aggregate bound suffices is that unit evaluation fixes the coefficient
of $X_j$ at one in the orthogonal decomposition of $Y_j$. Thus each
summand of the difference of the sums is itself a squared norm.

## Separation on the stable quotient

Assume compatible measures, torus measures on the target, convergence,
representatives and a geometric transfer $T$ for the ambient data. Take a
right source action and unital maps $i,j$ to a common commutative complex
algebra. Assume that the left and right auxiliary convolutions coincide
for pairs with $i(x)=j(y)$. The last hypothesis is separation of the
stable quotient by linear forms $d$ satisfying `ToralSystem.Generator`.
The system may vary with the form. There are two cases.

* The pullback $d\circ T$ realizes a usual vector $Y_z$. The auxiliary
  restriction of $d$ and both source restrictions of the corresponding
  triplet $X_z$ factor through $j$ and $i$ respectively by a common linear
  functional.
* The auxiliary restriction vanishes, and $d\circ T$ realizes a vector
  orthogonal to every $Y_z$ in the system.

Then `Compatible` holds for every pair in the common image, the ambient
units match, and every algebra homomorphism $b$ with $j\circ b=i$ gives
`PairMatches` on $(x,b(x))$ for all $x$. Surjectivity of $j$ is unnecessary.
The statement leaves open the construction of the geometric transfers,
the Satake maps and the separating systems, including their norm bounds,
for a given endoscopic datum.
