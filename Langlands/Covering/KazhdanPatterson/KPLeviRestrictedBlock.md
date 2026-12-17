# Block maps on the restricted product of local covers

For KP trace cover data, `powerFamilies` consists of restricted families in the local extensions whose projected determinants are $n$th powers at every place. For a positive ambient rank and a chosen block, `restrictedBlockInclusion` sends such families for the block to restricted families for the ambient cover. Each coordinate is `placeBlockInclusion`. Images of distinct blocks commute, and the map sends the kernel of the block `coverMap` into the kernel of the ambient `coverMap`.

The construction derives from uniqueness of integral splittings on power determinants. At a tame finite place the degree is a unit in the valuation ring since its inverse is integral. Compare the two maps from the integral linear block obtained by lifting to the block cover before inclusion or by first including in the ambient integral group and then lifting. They agree on matrices of power determinant by `eq_of_integral_power_splittings`. Thus the block map preserves the lifted level there. The tame finite places are cofinite, so the image family is restricted.

Commutation follows coordinatewise from the place formula. A family in the kernel projects everywhere to the identity and has product of central coordinates one. Each place map preserves those central coordinates, giving the assertion on kernels.
