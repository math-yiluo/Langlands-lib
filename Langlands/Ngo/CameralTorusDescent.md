# Descending the split torus and evaluating characters

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.4, (1.4.2)
and §1.4.4, describes the contracted product and the action of the
semidirect product on its split model. The following construction
implements this description for the root datum action of
[`CameralTorus`](CameralTorus.md).

Given a left action `a` on the datum, `torusAction` takes a group element
to the automorphism of the diagonalizable group dual to the **inverse**
of its action on the character lattice. Composition of diagonalizable
maps reverses order, so this is a left action. For any twisted group `J`
for this action, `TorusDescent.eval` takes the inverse of a frame chart
and evaluates the resulting split point on characters.

For naturality we write the given point in the original chart. Its
restriction has the restricted split coordinates in the restricted chart,
and evaluation pulls back by the map on global units. For a change from
$s$ to $sq$, write the point in the new chart instead. In the old chart
its coordinates are acted on by `torusAction` at $q$. Evaluating those
coordinates at $a(q)\chi$ cancels the inverse and gives evaluation in
the new chart at $\chi$.

When the lattice is finite free, local sections of the torsor give
isomorphisms to the base changes of a split torus, proving `isTorus`.
The lemma `cameralTorus_of_frames` assumes affine twist existence and a
torsor for the semidirect product equipped with a natural assignment of
sections to pairs of outer frames and lifts compatible with constant
translations. It applies `TwistedGroup.exists_of_descent` to the action
from `weylLift`, obtains commutativity from the torus property, and uses
the preceding evaluations at the assigned sections.
