# Projection and insertion for idèles

`Langlands.KTheory.idelePlaceComponent` and `singlePlaceIdele` are the
projection and one-place insertion for `NumberFieldPlace K` and
`placeCompletion K v` from `NumberFieldHilbertSteinberg`. They relate
NYLL's `IdeleGroup` to the completions used for local symbols. At finite
places they use the inverse and forward maps of the equivalence between
absolute-value and adic completions. At infinity they use the given
components directly.

The isometry of completions carries integral units to elements of norm one
since both a unit and its inverse have norm at most one. The restricted
product condition thus gives membership in `placeUnits` at almost all
places. The principal component formula follows from
`finitePlaceLocalArtinInput_units_map_algebraMap` and the infinite-place
embedding. Projection after insertion gives the input at the same place
and one elsewhere by NYLL's `SinglePlace` component formulas and the
inverse law for the finite comparison.
