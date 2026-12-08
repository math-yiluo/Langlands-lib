# Transport of scalar-power cokernel systems

The condition `IsPowerCokernelSystem` describes the transition maps of an
inverse system by scalar cokernels. `IsPowerCokernelSystem.ofIso` transports
this condition through an isomorphism of diagrams. Naturality compares the
transition maps, and the stage isomorphisms commute with scalar
multiplication.

`IsPowerCokernelSystem.map` applies a functor that preserves cokernels,
zero maps and the specified scalar multiplications. This carries the
cokernel cofork of each transition to a cokernel cofork for the image
scalar power.

If \(b=u a^e\) for a unit \(u\), then killing \(b^n\) and killing \(a^{en}\)
are equivalent for any morphism. The equivalence of the two vanishing
conditions gives `IsPowerCokernelSystem.of_associated_pow`. This is the
change of exponent used for powers of a rational prime in a discrete
valuation ring.
