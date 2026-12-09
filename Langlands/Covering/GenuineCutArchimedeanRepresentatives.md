# Cut representatives with small finite component

The radical of the standard maximal block parabolic of shape `(a, b)` has additive coordinates in rectangular `a × b` matrices. The corresponding quotient for the constant-term integral is the space of `a × b` matrices over `𝔸_K / K`.

`cutFinitePart` is the continuous additive homomorphism projecting each matrix entry to the finite adeles. `exists_compact_cut_representatives` proves that every class in the matrix quotient has a representative in a fixed compact set of adelic matrices whose images under `cutFinitePart` belong to a prescribed neighborhood of zero. The archimedean components therefore belong to the continuous image of this compact set under entrywise projection.

The argument uses `AdelicGroupPoints.denseRange_finiteAdeles_algebraMap` entry by entry. Starting from any lift of a quotient class, add a rational matrix to put its finite component in an open neighborhood contained in the prescribed one. Take a compact neighborhood of this lift inside the inverse image of the open neighborhood. The images of the interiors under `matrixQuotientMap` are open and cover the compact quotient. A finite subcover gives the desired compact union. This is the additive matrix version of the compact representative argument in `AdelicUnipotentArchimedeanRepresentatives`.
