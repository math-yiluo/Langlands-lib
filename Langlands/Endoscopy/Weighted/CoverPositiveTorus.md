# Compact orders in torus coordinates

The torus measures in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, motivate this comparison between the central product and the compact orders in the Lie calculation. Here the order of a torus means the index of its topologically unipotent subgroup in the common kernel of absolute values of rational characters.

`PositiveLevel.map` sends a positive level along a topological group embedding. Convergence of the successive \(p\)-powers is preserved and reflected by the embedding. Injectivity gives equality of the relative indices. For a torus the positive level on the common norm kernel is `torusPositive`, so its index is definitionally `LieSumData.compactOrder`.

Given a continuous group isomorphism of the torus points onto a stabilizer, `stabilizer_order` uses `TorusOrders.largest` to identify the image of the norm kernel with a specified largest compact subgroup. Composing with the stabilizer inclusion then gives a positive level with the same order in the ambient group.

For the central factor of a `CoverReduction` with `PowerData`, `center_maximal` identifies the integral subgroup with the common norm kernel. Compactness gives the inclusion into the norm kernel. The integral subgroup is open and the norm kernel compact, so every element of the norm kernel has a positive power in the integral subgroup. Power integrality for the model with toric special fiber gives the reverse inclusion. Consequently `center_order` realizes the central factor's index by the same torus order.
