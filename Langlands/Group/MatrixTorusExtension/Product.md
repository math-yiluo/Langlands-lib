# A central torus factor

This internal product calculation uses the actual commutative product and its two inclusions and projections. `coordinates` splits characters by restriction to the factors. Its inverse adds the two pullbacks, by the decomposition of the identity on the product.

For `product_maximal`, the product inclusion is closed by the closed immersion theorem for tensor products. Projecting an element of its centralizer to the first factor gives an element centralizing the original maximal torus, as seen by testing against points with trivial second coordinate. The maximal torus centralizer theorem supplies the first torus coordinate. The second coordinate is unconstrained. Hence the product torus equals its centralizer on all test schemes and is maximal.

`fst_root` embeds the group as the first factor. The split monomorphism preserves nonzero weights. By weight restriction, a resulting weight on the original torus comes from a product root. Every product root comes from the first factor by the central kernel calculation `exists_root_of_mem_roots_tensor_comm`. Restriction along the first inclusion recovers the original root, which identifies its pullback as the desired product root.

`product_action` adds a trivial second coordinate to a normalizing point and the identity to its torus automorphism. Naturality of inner conjugation along both projections proves the normalizer equation. Pullback along the inverse product automorphism acts by the original Weyl action on the first character and leaves the second fixed.
