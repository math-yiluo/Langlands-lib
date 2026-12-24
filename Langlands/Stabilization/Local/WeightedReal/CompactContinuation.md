# Strong continuation from the compact types

`CompactContinuationStatement` gives the Hilbert space step for the
normalized operators used in the weighted characters of Waldspurger,
*La formule des traces locale tordue*, §2.7, and Arthur, *Canonical
normalization of weighted characters and a transfer conjecture*, §2,
Proposition 2.3. It is a criterion for obtaining the compact-type hypotheses
of `ContinuedTraceStatement` and a fixed inverse at a singular base point.

Let $V$ be a complex Hilbert space with a representation of $K$. Assume the
finite vectors $F$ are dense, their representation is semisimple and the
canonical isotypic projections $p_i$ form an `IsBlockFamily`. In particular
the spaces $H_i=p_i F$ are finite dimensional. Assume continuous maps
$\ell_i:V\to H_i$ extending $p_i$ are given. Write $j_i:H_i\to V$ for
inclusion. These hypotheses express the properties needed of a compact
subgroup action. The statement allows any group with these properties.
There is no assumption that the $p_i$ are orthogonal for the Hilbert norm.

Use real coordinates $e$ on $a^*$ and write $j(x)=i e(x)$. Let $D$ be open
dense in the complex coordinates, with dense preimage $U$ under $j$.
For each chamber $S$ take unitaries $T_S(x)$ on $V$. Only the values on
$U$ enter the hypotheses. This common source and target allows an initial
identification of each target with $V$ by a fixed unitary. Require that
$T_S(x)$ commute with the action of $K$ on $U$. For adjacent chambers
require $T_S(x)T_{S'}(x)^{-1}$ to depend only on the indicated rank-one
coordinate there (`TransitionsOn`). Assume the matrices
$\ell_i T_S(x)j_i$ are the restrictions of weakly holomorphic matrices
$G_{i,S}$ on $D$ with `HasRootHyperplanePoles` for every scalar observation.
The possible poles are locally cleared by powers of products of linear
forms through the center of expansion. Their directions are real and
nonzero on real coordinates, as in `UnitaryContinuationStatement`.

The result gives unitary families $W_S$ equal to $T_S$ on $U$. Both $W_S$
and their inverses are strongly continuous everywhere. On each finite
vector the action of $W_S$ is real analytic. There are unitary families
$N_{i,S}$ on the $H_i$ with analytic orbits and the rank-one transition
identity at all parameters. For every $x$ one has
\[
 W_S(x)j_i=j_iN_{i,S}(x),\qquad
 \ell_i W_S(x)=N_{i,S}(x)\ell_i,\qquad
 \ell_i W_S(x)^{-1}=N_{i,S}(x)^{-1}\ell_i.
\]
These identities allow the use of $W_S(x)^{-1}$ on the full space even
when only the displaced parameter is regular. Construction of the generic
unitary maps and the meromorphic continuation of their matrices are
separate inputs.
