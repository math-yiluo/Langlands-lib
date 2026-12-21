# Centralizers of semisimple elements

Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`), §1, pp. 11–13, takes the neutral component
of a centralizer in the central quotient, then takes its preimage in the
original group. When the central data are trivial and the derived group is
simply connected, he uses connectedness of the full centralizer in passing
from (1.4) to (1.6).

`SemisimpleCentralizerStatement` states the structural results behind these
operations for a single connected reductive group $G$ over **any** field
$F$ of characteristic zero. The generality in the field allows the same
assertion at a place and globally. A section $x$ is semisimple if its image
in every finite dimensional matrix representation over $F$ acts semisimply.
The two conclusions are

* $C_G(x)^\circ$ is connected reductive.
* If the derived group of $G$ is simply connected, $C_G(x)$ itself is
  connected reductive.

These are the reductivity theorem for semisimple centralizers and the
connectedness theorem of Steinberg in the form used here. The centralizer
is the closed representative of the point centralizer functor. The neutral
component is taken as a group scheme, before taking rational points.
No assertion about connectedness of the full centralizer **in the quotient**
follows just from simple connectedness of the derived group upstairs.

`CentralQuotient.descendant_reductive_of_lift` proves a consequence assuming
this statement and `RationalComponentRatioStatement`. For a central quotient
$q:G\to Q$ by an induced torus and a semisimple lift $x\in G(F)$, the first
clause of the rational comparison says that the inclusions of $C_G(x)^\circ$
and $q^{-1}(C_Q(qx)^\circ)$ represent the same subgroup functor of $G$.
Uniqueness of representatives gives an isomorphism. Transporting reductivity
across this isomorphism proves it for the group on which the descended
coefficients are evaluated. This lemma only concerns sections with a given
semisimple lift.
