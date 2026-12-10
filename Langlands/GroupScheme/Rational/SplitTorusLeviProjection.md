# Comparison of projections to split torus Levis

An isomorphism with a product of copies of \(\mathbb G_m\) reduces equality of
maps from a unipotent group to the equality of their coordinate characters.
Every such character is trivial by `IsUnipotent.rationalCharacter_eq_zero`.

When Levi-first multiplication is an isomorphism, two homomorphisms from the
parabolic to a split torus agree if their restrictions to the Levi agree. They
agree on the radical by the preceding argument, hence on the product by
`subgroupMultiplication_postcomp`. Cancelling the multiplication isomorphism
gives equality on the parabolic. For compatible Levi inclusions, composing
each projection with the new Levi inclusion gives the prescribed map of Levis.
This proves `splitTorusLeviProjectionComparison` for any homomorphic
retractions of the Levi inclusions.
