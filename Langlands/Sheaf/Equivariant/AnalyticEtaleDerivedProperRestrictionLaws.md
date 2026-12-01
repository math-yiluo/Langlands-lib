# Laws for derived proper pullback on analytic étale sites

For a proper étale map of localized analytic spaces, the exact sheaf restriction and the map on compactly supported sections give a map on bounded-below compactly supported complexes. The source and target are Hausdorff and have the stipulated field-valued geometric point families surjective onto their underlying spaces. The coefficients are modules over a commutative ring in the universe of the point-indexed sheaf construction.

`etaleCompactComplexRestriction_id` identifies derived restriction along the identity with the identity. `etaleCompactComplexRestriction_comp` compares two successive restrictions with the restriction for the composite using the canonical identification of the sheaf restriction functors. The section laws come from uniqueness of maps to the terminal étale test and the inclusion of compactly supported sections into all sections. The exact-source composition and source-change naturality laws carry those section identities into the derived category.

The versions `etaleCompactComplexRestriction_id_of_eq` and `etaleCompactComplexRestriction_comp_of_eq` use the sheaf comparisons on specified étale arrows equal to an identity or a composite. Substitution reduces them to the laws for the literal arrows. This also gives the laws for images of identity and composite arrows under level diagrams.
