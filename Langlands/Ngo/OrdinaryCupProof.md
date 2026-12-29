# Transport of the cameral character condition

`ordinaryCup` proves `OrdinaryCupStatement`. For a fixed point of the dual torus, `torusDuality` gives a character by pairing the point with the torsion class of each cohomology element. The cup characterization at the identity element supplies a finite Galois splitting field in the original closure. Compose its embedding with the given isomorphism of separable closures. The resulting algebra structure is compatible with the base field since the composite is a map of algebras over that field.

`Counting.orbitCupChange` then gives a fixed point in the second closure. Applied to any witnesses for `InClosure`, it also identifies cup values on the two sides. Unpack the transferred lift and lattice chart in `HasCharacter` and `IsParameter` and use that identification in each direction. For any image of a permitted parameter, the character constructed on the original closure evaluates at the required transported cup values.
