# Connected coordinates at a packet table entry

`TableCoordinatesStatement` realizes the coordinates of `ClassicalComparison`
for varying Whittaker data using the full packet at the chosen normalization.
The source is the passage between full and connected packets in Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, Remark 1.6.2(1)–(3),
pp. 22–23. The application is to the tempered situation of Corollary
D.1.3, pp. 180–181.

Fix the table of local groups and parameters and one key $x$. Use a
classical packet $X$ at this parameter and a Whittaker datum $w'$.
The full realization `X.full w'` may depend on this normalization.
It can be the table entry `B.packet x` when the normalizations agree.
If its pairing is onto the characters of the full component quotient,
the map from full occurrences to connected labels is onto. Indeed the
component inclusion splits over $\mathbf F_2$, and the irreducible
characters labelling distinct connected members are different.

The second conclusion uses a topological group isomorphism $\beta$
from the connected group to the table's identity subgroup, transporting
the given Haar measure to the restriction of the full one. Fix an
involution $c$ on the connected group. `FibreRestriction` describes
the branching data for each connected label without reference to
test functions. In the connected case there is at most one occurrence in
the fibre and its restriction realizes this member. For the even
orthogonal row an element of order two realizes the transported
automorphism, preserves Haar measure by conjugation and represents
the other component. Full labels in a fibre are distinct, each
restriction contains the chosen member, and the fibre is closed under
determinant twist in the indicated intertwining sense.

Under these hypotheses one obtains coordinates with exactly $\beta$,
extension by zero via `tableConnectedTest`, and $c$. In particular,
on every averaged test the sum of full traces in a fibre equals the
connected trace multiplied by the component index. This is a trace
identity on invariant tests. It asserts no uniqueness of a generic
representation of the full even orthogonal group.
