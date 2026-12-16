# Spherical Levi evaluation at a tame place

`KPTraceCoverData.HasLeviTensor` is a local sufficient condition on a parameter and the given tame lines of a family of discrete blocks. It uses an ambient admissible representation with a one-dimensional spherical space and the prescribed central action. Its parameter is measured on that space. The condition asks for a compatible common group of lifts with `DetectsOutside` and a weighted map to the tensor of the block representations nonzero on a spherical vector. No irreducibility of the ambient representation is required.

`HasLeviTensor.evaluation` deduces `HasLeviEvaluation` of `KPLeviDiscreteProduct` as follows.

* `TameLeviLine.level` identifies the spherical model level with the chosen tame splitting range. For an arbitrary functional on a block, right level invariance follows from the fixed vector and central covariance follows from the central action. This proves `TameLeviLine.isKPBlockFunction`.
* Choose a functional taking value one at the block vector. Compose it with compact averaging over the splitting range. The result is level invariant and still normalized, since averaging fixes the vector. The fixed space is one-dimensional, so the resulting functional gives its coordinate in the basis consisting of the chosen vector. This is `TameLeviLine.exists_levelDual`.
* Apply `KPLeviPresentation.HasTensorMap.isProduct` with these functionals. Then `KPLeviPresentation.Compatible.hasKPLeviProduct` supplies the mixed product rules required by `HasLeviEvaluation`.

The construction is internal to the local Euler product argument. It leaves the existence of compatible lifts, the detection condition and the nonzero weighted tensor map as assumptions.
