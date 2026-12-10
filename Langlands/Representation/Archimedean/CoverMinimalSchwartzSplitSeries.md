# Schwartz preimages from the minimal split operators

The compact generator has finite translation span. A finite-rank convolution projection on the lifted compact group fixes it. A normalized smoothing test near the identity makes the compressed action invertible throughout the compact parameter neighborhood. The Cayley–Hamilton smoothing combination then fixes the induced generator.

For any mixed orbit word and any weight, the split average grows at most geometrically in the split time. The residual bound allows an arbitrarily fast geometric decay in supremum norm, controlled by a continuous seminorm of the compact input. Choosing its rate to dominate the growth of the given coordinate bounds the lifted correction by a multiple of \(2^{-n}\). These estimates give a jointly continuous, weakly holomorphic Schwartz series.

The integrated action of each Schwartz correction on the chosen generator equals the corresponding compact correction. The integrated action is continuous in the test, so the sum of its values is the telescoping sum recovering the compact input. `SchwartzSplitSolution` records this equality and the regularity of the preimages on the interior of the parameter neighborhood.

The construction implements the smoothing, split translations and telescoping argument in Bernstein and Krötz, *Smooth Fréchet Globalizations of Harish-Chandra Modules*, §12.1.5, proof of Theorem 12.8.
