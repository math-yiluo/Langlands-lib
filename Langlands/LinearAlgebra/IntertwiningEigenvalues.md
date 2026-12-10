# Eigenvalues of intertwined operators

`hasEigenvalue_iff_of_intertwines` transports a nonzero eigenvector through a linear equivalence that intertwines two endomorphisms. Linearity preserves its eigenvalue equation, and injectivity preserves its nonvanishing. The inverse equivalence gives the converse.

`hasEigenvalue_baseChange_iff` tensors the intertwining equivalence with a scalar algebra and checks the new intertwining equation on simple tensors. `hasEigenvalue_iteratedBaseChange_iff` uses associativity of tensor products over a tower \(R\to S\to F\) to compare \(F\otimes_R M\) with \(F\otimes_S P\) from a given equivalence \(S\otimes_R M\simeq P\). It checks the equation on tensors \(a\otimes m\) using the assumed equality on \(1\otimes m\), then extends both operators through the final scalar algebra.
