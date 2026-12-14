# Local scalar bounds near a singular matrix

`kpTraceScalarBound U V` consists of scalars whose rank-th powers lie in the ratio of the determinant images of `V` and `U`. It contains every scalar that carries some conjugate of an element of `U` into `V`.

For a characteristic-zero nonarchimedean local field and positive rank, the power map on the unit group is proper. `kpTrace_isProperMap_pow` uses `LocalField.powerMapProperties_units_field` for the open mapping property and finite kernel, applies `compactKernelProperMap` onto the range and includes this open and closed subgroup into the unit group. Thus `isCompact_kpTraceScalarBound` follows for compact `U` and `V`.

`kpTrace_avoid_singular` takes a compact set of regular semisimple matrices and a matrix which fails to be regular semisimple. In a neighborhood of the latter, all conjugates and scalar translates avoid the compact set. To see this, fix a compact neighborhood and form the scalar bound. The characteristic polynomial coefficient sequences of elements of the given compact set scaled back by elements of this bound form a compact, hence closed, set. All these polynomials are separable. The singular matrix therefore has a neighborhood avoiding this set of coefficient sequences, and conjugation preserves the sequence.
