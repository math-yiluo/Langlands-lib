# Traces of conjugate compressions at finite index

Let `ρ` be a representation by bounded operators, and let `C` be a Hilbert subspace. `conjugateCompression ρ C T g` is the compression of `ρ(g⁻¹) T ρ(g)` to `C`. For trace-class `T`, rectangular trace cyclicity gives the same trace as the ambient operator `T ρ(g) P_C ρ(g⁻¹)`, where `P_C` is the orthogonal projection onto `C`.

Suppose `ρ` is irreducible and unitary, `C` is nonzero and invariant under a finite-index subgroup `H`, and `T` is trace class. The sum of the traces of the compressions over representatives of `G ⧸ H` equals `c * operatorTrace T`, where `c` has real part at least one and is independent of `T` and the choice of representatives. The proof commutes the finite sum with the trace, then uses `exists_eq_scalar_of_finiteIndexConjugateStarProjection` to evaluate the summed projections. The sum uses every coset, even when several cosets give the same projection.
