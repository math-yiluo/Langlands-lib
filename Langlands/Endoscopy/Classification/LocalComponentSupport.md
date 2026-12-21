# Supporting Levis on the identity component

In the full even orthogonal case of the sign comparison in AGIKMS §5.4,
one uses a supporting Levi on the identity component. The construction
here relates a constituent of the restriction to the connected rational
support used by `PacketTable.Operators.Supports.full`.

Let $D$ be a rational chart with a topological group isomorphism from
its points to the distinguished open subgroup of a local group. Choose
a Haar measure on the rational points. Given a smooth irreducible $V$
on the subgroup, `RationalChart.componentLabel` takes the isomorphism
class of its pullback. The chosen representative is admissible by the
finite-length admissibility theorem for the rational system.
`componentLabel_iso` identifies it with the pullback. A nonzero map
from $V$ to the restricted packet representation is injective by
irreducibility. Pullback preserves its underlying linear map, so
`componentLabel_occurs` obtains an actual subquotient by using the
isomorphism for the quotient map.

`ComponentSeries` is the cuspidal series condition on the pullback
itself. The isomorphism transports the series at the support chosen
for the label. Rational cuspidal support association and the equality
of cardinalities of associated simple-root subsets then show that
every such series has this same support cardinality.

Suppose the full model computes the exponent as
$z+(\lvert R\rvert-\lvert I\rvert)$, where $z$ is the split-center
rank of $D$, $R$ indexes its simple roots by a bijection, and the image
of $I$ gives a cuspidal series of the pullback. The internal lemma
`Operators.supports_of_component` uses the cardinality calculation to
identify this exponent with the connected model rank. This supplies
the rank and occurrence conditions for the standard Levi at the
connected label's chosen support. The indexing set and rational roots
may live in different universes.
