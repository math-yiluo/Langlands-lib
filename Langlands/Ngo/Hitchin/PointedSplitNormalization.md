# Simultaneous normalization of the pointed split family

In Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §5.4.2
and proof of Proposition 5.4.3, printed pp. 95–96, the normalization of
the split cameral curve varies over the pointed normalization space.
`PointedSplitNormalizationStatement` spells out the two changes of base
in this construction. It allows any family of relative equivariant
normalizations from §5.2 over a scheme `N` over the generically regular
open. With the universal family, the new parameter scheme is precisely the
one used in §5.3.3.

First pull back along `forgetToRegular` from the pointed space at a fixed
rational mark. Then take the product over the curve with the finite étale
splitting cover `P`. The statement gives an étale map `h` from this split
curve family to the original cameral family. `IsPointedSplitProjection`
specifies its coordinates. It keeps the point of the toral scheme over the
curve and projects the pointed parameter to the generically regular open.

Over the resulting parameter scheme `pointedNormalization`, the split
family is required to be a projective flat family of reduced curves in the
sense of `IsReducedCurveFamily`. The conclusion also gives a simultaneous
normalization `E`, with a cartesian square over `h` identifying its source
with the pullback of the given source. The projection to `N` agrees along
both paths. The action on `E` is equivariant over `splitParameterAction`,
the semidirect product action viewed over the pointed scheme. The statement
only uses the change of frame law in `DeckSections` for this action. The
torsor and order hypotheses enter separately when constructing a marked
cover for the specialization theorem.
