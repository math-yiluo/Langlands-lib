# Irreducible components after extension of the ground field

`exists_reduced_fieldExtension_component_partition` identifies the irreducible
components after extending the ground field and reducing. The reduced extensions
of the original components are closed subschemes of the reduced extension of the
whole scheme. Their ranges are the inverse images of the original components.

Flatness sends a generic point of a geometric component to a generic point on
the original scheme. A generic point of the reduced extension of an original
component likewise maps to that original component's generic point. Any
generalization of its image in the full geometric scheme therefore lies in the
same closed subscheme. The closed embedding reflects specialization, so this
image is generic in the full geometric scheme. The induced map on generic points
is bijective because the original component of a generic point is unique.
The generic point bijection gives the equivalence on irreducible components.

This is the component correspondence used in the additivity of geometric genus
of [Stacks Project, Algebraic Curves, Lemma 18.1](https://stacks.math.columbia.edu/tag/0CE1).
