# Shifting the Moy–Prasad Lie grade to a nonnegative depth

The real-depth extension in Kaletha–Prasad (2023), §13.3.1, defines the
lattice at \(r\) using multiplication by \(\mathfrak m^{\lceil-r\rceil_+}\)
and the lattice at \(r+\lceil-r\rceil_+\). In this module a power of an
integral uniformizer generates that ideal, so membership can be tested after
multiplication by this single scalar. Its image in the fraction field is
nonzero. Thus the real-depth lattice is a unit multiple of the lattice at
the shifted index and inherits finite generation and spanning.

The shift \(\lceil-r\rceil_+\) stays constant on a right-hand interval
starting at \(r\). Under `IsPeriodic` the real-depth lattices decrease,
which lets the proof restrict the witnesses for strict-depth membership
to that interval and move them between the two indices. The same scalar
therefore identifies the strict parts and induces a quotient equivalence.
Surjectivity of the residue map upgrades this integral linear equivalence
to a residue-field linear equivalence. The representative formula for
`gradedAdjointMap` and linearity of the generic adjoint action give
equivariance for the filtration stabilizer.
