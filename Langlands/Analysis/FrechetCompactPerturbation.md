# Schwartz's compact-perturbation theorem

`Langlands.Analysis.FrechetCompactPerturbationStatement` states that a continuous real-linear map has closed range of finite codimension if adding a compact operator gives a surjection. The domain satisfies the complete first-countable locally convex hypotheses of Fréchet open mapping. The target satisfies the corresponding first-countable Hausdorff Baire hypotheses.

The proof uses the open mapping theorem to make the perturbed map open. It lifts the compact set containing the images under the compact operator of a zero neighborhood. Finitely many centers cover that lift by translates of half the neighborhood. Each correction leaves a residual that is half the image of another point of the neighborhood. These new points belong to a fixed bounded set, since they are twice differences of elements of the compact lift. The successive corrections use the summable powers of one half, so their partial sums are Cauchy and converge by completeness.

The span of the images of the centers is finite-dimensional and closed. Passing to the limit puts the image of the initial neighborhood in the sum of this span and the range of the original map. That sum contains a zero neighborhood by openness, so it is the entire target. The original range therefore has finite codimension. `isClosed_range_of_finite_cokernel` gives closedness.

This is the Fréchet-space corollary to Schwartz's second theorem. The compact lifting step follows footnote 11. [Serre's Exposé 16, pp. 16-6–16-7](https://www.numdam.org/item/SHC_1953-1954__6__A16_0/)
