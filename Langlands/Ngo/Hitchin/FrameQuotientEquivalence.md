# The Picard groupoid as a quotient by change of frame

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), uses a presentation by the action of the
fibre of the coefficient group at the mark on the rigidified Picard
group. Here the coefficient group is smooth and affine. Fix a field-valued
parameter, a marked point over that field and a `RigidifiedRepresentation`
$E$ of the framed classes. Write $M$ for the marked group and $U$ for
the framed group.

For every scheme $T$ over the parameter field, `frameQuotientEquivalence`
identifies the groupoid of unframed Picard torsors on the curve over $T$
with the groupoid of $M_T$-torsors $P$ over $T$ equipped with an
equivariant map $a:P\to U_T$. Its forward functor `toFrameQuotient`
sends $Q$ to its torsor of lifts to the framed chart. Full faithfulness
is supplied by `toFrameQuotientFullyFaithful`.

For essential surjectivity, `exists_quotientLift` descends the chart
object along $P\to T$ to $Q$, with a lift on $P$ representing $a$ and
recovering the given differences of sections on overlaps. By the
representing equivalence for lifts this gives a map $z$ from $P$ to
the frame torsor of $Q$. On every test, the difference from $z(v)$ to
$z(g\cdot v)$ equals $g$, which is also the difference from $z(v)$ to
$g\cdot z(v)$. Injectivity of the difference map proves equivariance.
An equivariant map between torsors is an isomorphism, and compatibility
with $a$ follows from the projection formula for the representing
equivalence. This yields an isomorphism in the quotient groupoid.

The equivalence is constructed separately on each test scheme. Coherence
under change of test scheme and existence of a framed representation are
separate issues.
