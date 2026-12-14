# Extension of unitary spherical Hecke characters

`unitaryWeylMap` acts on the complex group algebra of unitary cocharacters by permuting the exponents and multiplying each monomial by `chartWeylFactor`. This is the restriction to multiplier exponent zero of the twisted action used in `UnitaryPositionPolynomial`. Additivity of the Weyl exponent in the cocharacter gives multiplicativity of each map. The cocycle law `weylExponent_mul` gives the group action `unitaryWeylAction`.

`unitaryWeylMap_coeff` computes the coefficients of the image in the full cocharacter lattice. In particular every fixed element satisfies the twisted coefficient relation there, so `unitarySatakeImage` places it in the unitary Satake image. The orbit polynomial of any element under the finite Weyl group has fixed coefficients. Mathlib's `Algebra.IsInvariant.isIntegral` therefore proves `unitarySatake_integral`.

`exists_unitarySatake_extension` identifies the complex unitary Hecke algebra with its Satake image by `unitarySatake_injective`. The integral character extension theorem then extends any complex Hecke character to the full group algebra of unitary cocharacters. This is the unitary counterpart of the character extension step in `KottwitzSatakeCharacterProof`.
