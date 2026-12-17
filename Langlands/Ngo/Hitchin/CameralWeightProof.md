# Local weights of the split cameral normalization defect

`Langlands.Ngo.Hitchin.cameralWeight` proves `CameralWeightStatement`. It
localizes the cameral expression in Ngô Bảo Châu, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), Corollary 4.9.4
and Proposition 4.9.5, p. 70. The comparison with a Picard dimension is
a separate question.

For a geometric parameter, pull back `regularParameter` to the curve over
its field. At a point of that curve take all natural numbers satisfying
`FramedFibre.IsValue` for this section. A number in this relation is the
Lie defect dimension of a generically regular toral model on a disc,
with the completion property at every lift to the frame cover.
`existsCameralDisc_at` gives a presentation at each point and
`value_of_disc` proves the completion property. Thus each point has
at least one value.

The hypotheses on the twisted cover required by `FramedFibre.fibre_sum`
follow from `toralTwistCover` and the preservation of the morphism
properties by the line twist. For each geometric fibre the formula gives a
finite set of points such that every choice of values sums to `cameralDelta`
on every finite enlargement. It uses the normalization quotient on the
split curve and restrictions at the full orbit of a chosen frame above each
point. Equivariance determines the other frame components from one, so the
calculation requires no division by the order of the outer group.

`geometricWeight_of_finite_sums` compares the sums for choices differing
at a single point, after adjoining that point to the finite set. This proves
uniqueness even when the weight vanishes. Comparing sums before and after
adjoining an extra point forces all values outside the set to vanish.
Filtering for positive values now gives the required support and sum.

Finally, take any disc in the statement, allowing an extension of its
field. `FormalDisc.extend_pointSection_ne_bot` gives generic regularity.
The specialization of the regular parameter agrees on the extended disc
with the `pointSection` of the parameter by functoriality of pullback and
the given equality of structure maps. Thus for every prescribed equivariant
presentation satisfying the discriminant and finiteness conditions,
`value_of_disc` puts its dimension in the relation at the indicated point.
Uniqueness identifies it with the weight.
