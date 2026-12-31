# Restriction to the original group

For a `Cover`, `emb` restricts the central isogeny along the first inclusion. `square₀` restricts its torus square in the same way. In `points`, evaluate every target character on the image of a given torus point. Pullback is the prescribed restriction, so the image homomorphism on the character lattice is precomposition with the given lattice map.

`closed` first obtains a closed immersion of tori from surjectivity of character pullback. On any test scheme a point in the kernel of `emb` maps by the first inclusion into the central kernel of the isogeny. Projecting the commutation equation back to the first factor puts that point in the maximal torus centralizer, hence in the maximal torus. The monomorphism criterion for a restriction now applies. The image theorem for a monomorphism from a smooth connected affine group gives a closed subgroup.

`generate` lifts a target complex point through the surjective isogeny over the algebraically closed field. The lift factors as a point in the second factor times a point in the first factor. The second factor commutes with the entire product, so its image is central by surjectivity on points. These arguments are internal consequences of the stated cover properties.
