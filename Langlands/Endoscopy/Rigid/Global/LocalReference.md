# Local points at a rational reference pair

The comparison with the local rigid factor in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), proof of Proposition 4.4.1, uses points over a completion as well as their images over the algebraic closure of the completion.

`LocalReference` records a point of the endoscopic torus and a point of the inner form over the completion. Applying the inverse matching isomorphism and including the original torus gives `originalPoint`. Including the endoscopic torus directly gives `endoscopicPoint`. The two required extension identities say that the original and inner points give the specified localized geometric points. The geometric centralizer of the original point is required to be exactly the image of the completed original torus on geometric points.

For any torus with this centralizer equality, `centralizerMap` restricts the codomain of the inclusion on points. Equivariance follows from naturality of the Galois action. If the torus is maximal, the inclusion is a monomorphism, giving injectivity, and the centralizer equality gives surjectivity. The map takes the chosen point subgroup into the ambient one whenever their maps commute with the inclusion. `LocalReference.center_square` checks the required commutation after base change for the derived center of the original group.
