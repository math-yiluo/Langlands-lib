# Simultaneous normalization after splitting the cameral family

`splitCameralFamily_geometry` supplies the family of curves and the equivariant
simultaneous normalization used in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Lemme 5.6.1 (published p. 100, source `ngo-2010-fundamental-lemma-published`).
The split family in `Langlands.Ngo.Hitchin.Delta` uses the product with a finite
étale scheme \(P\) over the curve and the action of \(W\rtimes D\). The argument
uses the conditions in Définition 5.1.1 (p. 91) before applying the direct-image
result of Proposition 5.1.2.

## The split family

The conclusion separates the possibility that \(P\) is empty. Otherwise its
image is nonempty, open by étaleness and closed by finiteness. The curve is
connected by geometric connectedness over a field, so the image is the whole
curve. The projection from the split cameral curve to the original cameral
curve is then a finite étale surjection by base change.

On the regular parameter open \(U\), `cameralCover_isGenericallyEtaleCurveCover`
applies to the restricted parameter. Composing this cover with the finite
étale surjection preserves the hypotheses by
`IsGenericallyEtaleCurveCover.of_finite_etale`. The parameter scheme is
Noetherian by the quasi-compactness and local finite type assumptions over a
field, hence so is \(U\). Thus `IsGenericallyEtaleCurveCover.reducedCurveFamily`
gives a flat projective family with reduced one-dimensional fibres after
every change of base to \(U\).

## Lifting the action

`DeckSections.equivariantNormalization` works over a general relative curve
\(X\to A\) with a group scheme acting on a cover \(Y\) over \(X\). Given a
relative equivariant normalization over \(S\to A\), write \(Z\to Y\) for its
map to the original family. Form the product with a finite étale scheme over
\(X\) on both sides of this map. The square with the two projections to
\(Z\) and \(Y\) is cartesian by pullback cancellation. Consequently
`NormalizationFamily.etaleLift` gives a simultaneous normalization of the
split family over \(S\).

The deck sections define the semidirect product action on this product with
\(Z\). Its first coordinate acts on \(Z\) by a section of the group scheme,
so the parameter in \(S\) is unchanged by the invariance field of the relative
normalization. This yields an action over \(S\) by `actionOver`.
`DeckSections.action_naturality` applied to the equivariant map \(Z\to Y\)
proves equivariance of the map of products. Applying the construction with
the deck sections pulled back to the curve over \(U\) gives the desired lift
for every supplied cameral normalization.

## The empty case

`Langlands.AlgebraicGeometry.fibrewiseNormalizationDefect_of_isEmpty` applies
to any empty total space. Every fibre is empty by projection to that space.
The whole fibre is therefore the empty open, whose ring of functions is the
zero ring. The sections of each normalization quotient form a module over
this ring, hence are zero. Tensoring with the coefficient space and taking
invariants again gives zero. If the set of defect values is nonempty, its
infimum belongs to the set and thus equals zero. If it is empty, its infimum
in the natural numbers is zero by definition.
