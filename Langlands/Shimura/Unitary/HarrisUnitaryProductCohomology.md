# Relative cohomology from the Harris unitary product test

Let `G` be the group of the Harris matrix involution and let `A` be its factor
at the distinguished index `d`. The compact complement `C` is the kernel of
projection to `A`. The construction holds for every matrix size `n : ℕ`.
For `n ≥ 1`, the factor `A` is `U(n − 1, 1)` with maximal compact
`K₁ = U(n − 1) × U(1)`. It is noncompact for `n ≥ 2`. The other factors are
`U(n)`. At `n = 0` all groups are trivial.

For a finite-dimensional coefficient representation `W` satisfying the
Harris differential condition, let `M` be a subrepresentation of its
restriction to `C`. The character `χ_M(c)` is the trace of the action of
`c` on `M`. The theorem
`IsHarrisUnitaryDifferential.continuous_complementCharacter` writes this trace
as a sum over a finite basis of `M`. Each diagonal matrix coefficient is
continuous by `IsHarrisUnitaryDifferential.continuous_complementMatrixCoefficient`.
The definition `harrisUnitaryCoefficientProductTest` uses this continuity to
form the compactly supported test `(a,c) ↦ f(a)χ_M(c)` on `A × C ≃ G`.

The theorem `exists_nontrivial_harrisUnitaryTensorCohomology_of_hasTrace_productTest`
assumes that `M` is an irreducible complementary type and that the Lie action
on `W` is irreducible. It uses a continuous, topologically irreducible unitary
representation `σ` of `G` on a Hilbert space, with its compact-finite vectors
carrying a compatible differential `(𝔤,K)`-action. The measure on `G` is
transported from the product of Haar measure on `A` and inversion-invariant
probability Haar measure on `C`. The distinguished test `f` belongs to the
noncompact-place test pair for the coefficient multiplicity space of `M` in
`W`. Under these hypotheses, if the integrated product test admits a nonzero
trace on `σ`, the relative cohomology with coefficients in the tensor product
of the compact-finite vectors and `W` is nonzero in some degree at most
`2 * (n - 1)`.

The proof factors the given trace witness as the compact character average
followed by the distinguished test operator. It applies
`exists_nontrivial_harrisUnitaryTensorCohomology_of_characterIntegral` to those
operators. That theorem transfers the trace to the distinguished multiplicity
representation and uses the Euler–Poincaré trace identity of the test pair.

Source. Laurent Clozel, *Représentations galoisiennes associées aux
représentations automorphes autoduales de GL(n)*, 1991, proof of
Proposition 4.11(ii), equations (4.17) and (4.20), printed pp. 129–130.
