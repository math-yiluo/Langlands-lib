# Geometry of the marked component

`ComponentDeck.normalized_curve` treats a smooth proper geometrically
connected relative curve of dimension one, a parameter over a perfect
field, and a normalization of its Noetherian split cameral cover. The
toral map is finite and étale over the regular open and the splitting
cover is finite étale. The mark on the normalization has prescribed
coordinates, with regular toral image.

The connected component of this mark is smooth, proper and integral of
dimension one over the parameter field. Its projection `markedProjection`
to the curve over that field is finite, flat, surjective and locally of
finite presentation. These are the `CurveProperties` needed for the
induced torus degree calculation. The component is the one selected in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.4.2, p. 95, for
the monodromy used in Proposition 4.10.3, pp. 72–73.

The proof first treats a general finite map from a normal locally
Noetherian scheme to a smooth proper integral curve over a perfect field.
A component meeting the étale part has an open nonempty image there. This
image is dense in the base. The component is closed, so its image under
the finite map is closed and hence the whole curve. The component is
integral by connectedness and normality. Dominance over the smooth curve
gives flatness by the generic point criterion. The finite flat surjection
preserves dimension, so normality and perfection of the field give
smoothness of relative dimension one. Properness follows by composition.

For the split cameral cover, the two pullback identities identify the
characteristic at the mark with the image of its toral coordinate. Thus
the mark lies over the regular open. Here the split cover is étale and
the normalization is an isomorphism, giving the required étale part.
