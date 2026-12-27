# Elliptic support in products of orbital classes

The projection of the discrete elliptic set in J. Arthur, *A stable
trace formula I. General expansions*, §2, pp. 30–31, involves a
rational condition and a condition on the product of local basis
vectors. This module treats the rational witnesses on orbital
classes and isolates the basis condition for the remaining indices.

For an enlargement from \(V\) to \(S\), `productClass_eq` identifies
the underlying set of the prescribed product class with the inverse
image of the two classes under restriction. The inclusion in the
product data suffices. Glue a point from each class, use this point
as representative of the product class, and factor its orbit using
height correction. Changing representatives in each factor then
gives equality.

`elliptic_factor` retains a rational witness at \(V\), taking the
full class of its restriction to \(S\setminus V\) for the added
factor. A product of compact subgroups bounds all the powers there.
`elliptic_projection` starts with a rational witness in the product.
Its added restriction is bounded modulo the torus. `RationalAdjustment`
asks for a rational elliptic element of the same component and
original local class that is bounded outside \(V\). Under this
condition the adjusted point witnesses ellipticity at \(V\).
`CompactImages.adjustment` proves the condition with unchanged
point when the central images are compact at the added places.
Together the two directions give `elliptic_iff_product`, with an
existential quantifier over the added factor.

`ReflectsOrbital` asks that a product basis index which is orbital
and outside the unipotent part have orbital original index.
Under this hypothesis and `RationalAdjustment`, `remaining_of_reflection`
identifies the given enlarged class with the corresponding product
by the pairing identity and injectivity of orbital indexing. The
projection theorem and the two restrictions of the rational point
then give `RemainingElliptic`. The reflection and general rational
adjustment hypotheses are separate from the projection result on
unipotent indices.
