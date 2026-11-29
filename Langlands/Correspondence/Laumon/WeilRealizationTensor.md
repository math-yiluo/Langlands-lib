# Deriving the tensor comparison for Weil realization

Let `X` be a separated finite-type scheme over a finite field `k` and let
`ℓ` be a prime distinct from the characteristic of `k`.

The arithmetic tensor with a flat module in degree zero and the native
Weil tensor with a lisse sheaf are induced by exact functors of sheaves.
`weilRealizationLisseTensorIsoOfSheafComparison` compares them if descent
to the geometric fibre and the comparison of coefficient models both
identify these exact functors with the same tensor on condensed Weil
sheaves. The proof cancels the coefficient equivalence and derives the
resulting isomorphism. Fully faithful inclusion then gives the comparison
on bounded constructible complexes.

`IsoAlgebra.tensorWithIsoOfIso` supplies the change of the fixed sheaf
along an isomorphism commuting with Frobenius. The tensor comparison
applies to the kernel factor of Laumon's Fourier transform (Laumon 1987,
(1.2.1.1), p. 141).
