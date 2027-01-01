# Stable product conditions from measured local comparisons

This file applies `SourceJointSeparation`, `SourceJointFibres` and
`SourceMeasuredRows` in the source product setting for Arthur, *A stable
trace formula III*, §5, Corollary 5.2(b), pp. 71–73. The conclusion
`JointMaps.supports` provides the row and component conditions
`MinimalProducts.Supports` for the regular stable sums of a discrete
geometric model.

At a discrete level, `finiteSlots` identifies the finite places of the
level with the finite indices among all its places. `JointMaps` has one
map into the measured test space per finite index and a single map at
infinity producing a function of all the infinite points. `function`
multiplies the finite evaluations and the joint infinite evaluation.
`Realizes` requires this function to belong to the measured full test
space and to agree with the prescribed multilinear product on each
component of the height subgroup. These are analytic and pointwise
hypotheses on the product.

`Realizes.family` uses this formula to give a joint test for each tuple.
The `slot` lemma follows from the bijection of finite indices and the
unchanged infinite input when updating at a finite place. Surjectivity
of the global component indices and `Model.realize_apply` give the
identity of functions on the entire height domain in `restrict`.

For the places measured by a Haar family, `Matches` requires at each
finite place a stable source system and a set of detecting regular
points with the comparison `SourceFactor.Stable.Measured` for the local
test map. Given also a regular normalization compatible with the Haar
family, choose coherent lifts using coverage of the regular points.
For each finite place and height take the sampled stable evaluations.
`Measured.fibreRows` gives the local comparisons, and `sampled_fixed`
lets `FibreRows.separates` give a compatible replacement for each of
these evaluations. Now `factors_regular` supplies the factorization and
row span condition. `Detects.cover` applied to the source remainder gives
the component cover for the corresponding target. No individual
normalization of the global rows to a prescribed product is required.
