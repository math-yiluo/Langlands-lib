# Finite simple quotient tests for nilpotence

`Langlands.FiniteSimpleQuotientNilpotenceStatement` says that an Artinian
and Noetherian left module `M` over a ring `R` admits a finite family of
maximal submodules with the following property. If the composite of an
endomorphism of `M` with each selected simple quotient map is zero, the
endomorphism is nilpotent. The Lean statement expresses the zero
composites by containment of the image in each selected maximal submodule.

The descending chain condition makes the intersection of all maximal
submodules equal to the intersection of a finite subfamily. The
Fitting decomposition then gives nilpotence for an endomorphism with
image in that intersection. These are the standard finite-length module
arguments, as formalized by Mathlib's `Finset.exists_inf_le` and
`LinearMap.eventually_codisjoint_ker_pow_range_pow`.
