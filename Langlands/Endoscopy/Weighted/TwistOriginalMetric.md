# Ambient weights in two Euclidean realizations

The root arrangements used for the centralizers in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3, can place the ambient roots in different Euclidean spaces. The comparison here fixes the ambient torus, its inclusion and the data of the Levi torus. The two inner products must agree on the images of all pairs of Levi cocharacters.

`RootRealization.subtorusIsometry` uses equality of Gram matrices on the cocharacter generators to identify their spans isometrically. Every vector of the target span is in the image. A root with nonzero restriction is realized by a relative root of the ambient torus. Realizing that same relative root in the second space gives the required equality of restricted roots by testing inner products on cocharacters. This argument works in both directions, giving `subtorusIsometry_roots` even when the padding roots differ.

`TwistedLeviModel.originalLeviHeight_isometry` compares the two projections of the logarithmic character map. Their character pairings agree on the generating cocharacters and hence on their span, and the characters separate the heights.

For `originalWeight_isometry`, take a regular cocharacter determining the chosen chamber. Its image determines the corresponding chamber on the second side. The two unipotent radicals are therefore defined by the same cocharacter of the group. The proof uses one Iwasawa factorization in both height calculations and applies the Levi height comparison to its Levi factor. The isometric comparison of twisted weights now applies. No change in the metric on the Levi is allowed.
