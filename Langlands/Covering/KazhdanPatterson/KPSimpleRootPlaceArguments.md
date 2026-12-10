# The place arguments of an adelic simple-reflection kernel

`kpInfinitePlaceWeylLift` restricts a representative in the restricted product
of local extensions to one infinite place. An inverse permutation projects
there to the same unsigned permutation matrix in completion coordinates, and
its projection at every other place is the identity. The projected support
also determines commutation of disjoint-place factors, since over an
identity component the corresponding local lift is central.

The simple inversion set has one element. Applying the additive unipotent
splitting to the inversion parameter divided by the degree of the cover,
then taking the corresponding power, recovers the original split lift.
By `kpAdelicPowerOfLift_eq`, this is the canonical power lift used by the
rank-one real and complex kernels.
