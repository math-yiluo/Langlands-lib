# Extending a realized target test to its full component

`exists_targetAmbient` in `Langlands.Stabilization.Ordinary.HeightRowsAmbient`
constructs a continuous function on the product of the designated auxiliary
components. Its restriction agrees with `targetRealize` on that component of
the height domain. At each place the projection of its nonzero locus is
contained in the central translates of a compact set. These are the test
function properties used to study the conjugates in the orbital integrals
of [`HeightRows`](HeightRows.md).

## Joint continuity at infinity

The infinite block in [`JointTests`](../../Endoscopy/Global/JointTests.md)
allows functions of all infinite variables together. To use its plot
condition, `continuous_joint` exhibits the identity on the product as a
single admissible plot. For each component, connected reductivity supplies
affineness and a smooth relative dimension. Use the resulting affine point
charts and pull them back through `rationalPointsAffineHomeomorph`. With
these charts the rational to coefficient point map is smooth. The
coordinate characterization of smoothness in
`General.affineBaseChange_contMDiff_iff_coordinateSmooth` gives smoothness
of all the regular evaluations. The isometric embedding of the completion
in the complex numbers is real continuous linear, so composition preserves
this property.

Take the product of these charts over all infinite places.
`contMDiff_finitePi_iff` applied to the identity gives smooth projections.
Composing the preceding regular evaluations with these projections shows
that the identity satisfies the joint plot condition. The test on this plot
is smooth and hence continuous.

## Tensor evaluation and support

The two lemmas `continuous_pointEval` and `pointEval_compact_at` work for
tests obtained from transfer levels on any tuple of components. On a pure
tensor the ambient evaluation `LocalLabels.pointEval` is a product over
blocks. The infinite factor is continuous by the joint argument, and the
finite factors are locally constant on their respective point groups.
Continuity survives scalar multiplication and addition.

If the product is nonzero, each block value is nonzero. At a finite place
the local test supplies a central multiplier taking the coordinate into a
fixed compact set. At an infinite place use the corresponding coordinate
projection of the compact set for the entire infinite block. Inverting the
central multiplier writes the original coordinate as a central translate of
a point in that set. A sum uses the union of the compact sets, since a
nonzero value requires at least one nonzero summand.

Finally include the target tensor in the space built from the auxiliary
levels by `TargetLevels.toLevels` and evaluate on the designated tuple.
By the definition of [`TargetLevels.geometric`](RealizedTarget.md) this
agrees with the height realization at every point of that component in the
domain. This construction makes no continuity claim for extension by zero
across the height constraint.
