# The derived subgroup and the connected centre generate the group

Let `G` be a connected linear real reductive group, `D` its abstract
commutator subgroup and `S` the identity component of its centre.
The map `derivedCentreMultiplication G` from `D × S` to `G` is surjective
with finite central kernel. These conclusions hold without compactness of
the centre.

The commutator map from `G × G` to `D` has connected image through the
identity. Its image generates `D`, so the identity component of `D` is
all of `D`. The result `finite_center_identityComponentDerivedSubgroup`
applied to the connected ambient group gives finiteness of the centre of
`D`. On the kernel, the first coordinate equals the inverse of the
second in `G`, hence lies in the centre of `D` and determines the pair.
This defines the injective homomorphism `derivedCentreKernelProjection`.
Both coordinates are central in their factors.

To see surjectivity, a central Lie vector is fixed by the adjoint action
of `G` by `commute_center_of_mem_connectedComponentOfOne`. Its exponential
curve therefore lies in the centre and connects its values to the
identity. Thus the product image realizes all central Lie velocities.
`derived_le_subgroupVelocities_commutator` supplies the derived ideal.
The centre and derived ideal span the Lie algebra, so the image is open
by `isOpen_of_subgroupVelocities`, hence equal to `G` by connectedness.

When `G` itself has finite centre, every central exponential curve is
constant, so its initial velocity vanishes. The derived ideal then
supplies all velocities on its own, proving that `G` is perfect.

These are internal group and Lie algebra arguments for the decomposition
used in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), II.5.1 and
proof of II.5.4, printed pp. 40–41. The topology of the covering and the
linear realizations of the factors are separate questions.
