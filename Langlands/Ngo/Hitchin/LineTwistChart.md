# Scheme charts for a line-bundle twist

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), p. 56 and §4.2.3, pp. 57–58, twists the Lie algebra, the toral
bundle, the characteristic scheme and the characteristic morphism by an
invertible sheaf. A trivialization of that sheaf should recover the original
schemes and morphism locally. Here the base change can be any scheme over the
base on which a frame is given.

Let `C` be a scheme over `Y` with dilation `δ`, and let `e` trivialize the
pullback of the line bundle `D` on a test `Z` over `Y`. Each `W` over `Z`
has a canonical `testProjection` to `Z` in the slice over `Y`. Evaluation
in the restriction of `e` along this projection yields `twistTrivialization`,
an isomorphism of the two presheaves restricted to schemes over `Z`. Its
naturality follows from composition of restrictions and naturality of the
coordinates of a twisted point. The base change formula for the functor of
points gives `lineTwistLocalRepresentation` by the pullback of `C` to `Z`.

For any scheme model `T` of the twist, full faithfulness of the Yoneda
embedding over `Z` now gives `T.chartIso e` from the pullback of `T.bundle`
to the pullback of `C`. `LineTwist.chartIso_apply` computes the image of a
map out of `W` by translating through the pullback adjunction and evaluating
in the same restricted frame. For an equivariant morphism of schemes with
dilations, `Dilation.Equivariant.map_chartIso` proves the square with the two
charts commutes by applying this formula to the pointwise construction of the
twisted map.
