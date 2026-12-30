# Proper representatives for the loop product

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, pp. 84–86,
Proposition 4.15.1, uses local projective lattice quotients and the global
Picard stack modulo its affine part in the proof of properness. This module
derives a sufficient condition on families of representatives. It uses
the loop action and gluing of `DiscLoopProduct` on field-valued points.

`LoopBounds` uses two proper schemes over the extension field Ω. One maps
on Ω-points to the product of local Springer fibres, the other to global
Picard torsors. The following hypotheses concern these maps.

* Every local tuple translates into a specified truncation.
* Every global torsor is isomorphic to one from the global family tensored
  with the gluing of a translation from a specified set.
* The action of every such translation takes the truncation into the image
  of the local family.

The truncation and the set of translations are sets of points. They need
no chosen scheme structure. The second condition allows global torsors to
vary by a group such as the image of the local affine factors.

`LoopBounds.meets` first translates a tuple by a loop z to reach the
truncation. On the global side it applies the inverse of tensoring with
the gluing of z. The counit and the braiding of contracted products
identify the resulting tensor product with the original torsor. The second
translation then places the global torsor in the given family and the local
tuple in the image of its family. The two instances of `loop_orbits_iff`
compose in the orbit relation. Symmetry gives an arrow from the chosen
representative to the original pair.

For a quotient with the `QuotientPoints` comparison, suppose a family on
the product of the proper schemes evaluates on paired points to the
corresponding quotient objects up to isomorphism. `LoopBounds.representatives`
uses this family, properness by base change and composition, and the orbit
calculation to obtain the representatives of `ProductComparison`.
Construction of the quotient, both bounds and the family on the product
are separate geometric inputs.
