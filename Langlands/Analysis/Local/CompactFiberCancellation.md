# Averaging complete fibers in a compact group integral

An ultrametric additive ball about zero is an additive subgroup. A function supported in it with total integral zero has zero integral in the coordinates of every translated ball. If the center of the translate lies inside the original ball, translation preserves the ball and additive Haar measure. Otherwise the balls are disjoint and the integrand vanishes.

`compactFiberCancellation` proves `CompactFiberCancellationStatement`. The group is a compact Hausdorff second-countable topological group with its Borel σ-algebra and a finite right-invariant measure. The additive space is a proper second-countable normed additive group with its Borel σ-algebra and an additive Haar measure. The kernel is continuous on the product, its restriction to each ball parameter is a right translate of one fixed function on the group, and its integral over the closed ball of positive radius vanishes for every group parameter. The proof uses Fubini on the compact group and the closed ball. On a fixed ball parameter, the group integral is the original integral by right invariance. On a fixed group parameter, the ball integral vanishes by hypothesis. The Haar measure of the ball is positive and finite, so the common double integral forces the group integral to vanish. Without the Haar hypothesis the conclusion fails, for instance for the zero measure on the additive space.

These facts implement the averaging step of Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §8, Lemma 57, for additive upper-corner coordinates.

`CompactFiberCancellationProperty` gives the underlying proposition before the additional typeclass hypotheses of `CompactFiberCancellationStatement` are imposed.
