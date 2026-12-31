# Normalized smooth products at an imaginary offset

## Parameter convention

`NormalizedProductsAt` records `IntegralData.ProductLaw` for three sets of
integral data, an imaginary inducing exponent $τ$ on the first split
part, and the three pointwise spectral product formulas in coordinates
relative to $τ$. For a first lift $a$, the first and direct scalar
functions are evaluated at $ν+τ$ and the second at $μ+aτ$. The second
spectral product uses $a^{-1}μ$ in the original weight coordinates.

The operators act on smooth induced spaces at the **total** parameters.
The meromorphic families retain the fixed pictures of `ProductLaw`.
The law includes existence of normalized families and composition for
any three such families. `specialize` applies its imaginary specialization
to a smooth vector at $ν+τ$ whenever $ν$ is imaginary. This uses the sum
of the two real-part identities. The scalar formulas themselves are not
used to infer regularity at a zero of an individual denominator.

`of_translation` derives the three formulas from `SpectralProducts` for
a second system of blocks and translation of finite products over the
signed support. Each inversion set is a filter of that support. The
middle formula uses linearity of the inverse parameter equivalence and
$a^{-1}(aτ)=τ$.

## Complex torus data

`PinnedPath.complex_normalized` applies this calculation to a pinned
path and a realization of its weight and folded paths. It takes a
compatible split twist, unitary complex coordinate characters, and a
spanning split matrix description of a refinement with full split center.
The coefficient on the zero Levi is irreducible and unitary. The root
bases are Cartan paired, the wall scale is nonzero, and the positive
measure scale equals the modulus of the nonzero complex additive
character parameter. The wall tests are for the centered adjoint blocks.
The block action is required for the original determinants at $-1$.

The offset is `torusExponent P d`, imaginary by the spanning assertion
on the starting split part. Centering preserves unitarity by the
refinement calculation in `centeredData_unitary`. It preserves the block
determinants at $-1$ by `centeredData_angular` and `angularComplex_block`,
since $-1$ has modulus one. The proof applies `PinnedPath.complex_product`
to the centered parameter for the smooth law and then
`centered_spectralProduct` for the original scalar formulas. The integral
data are `pinnedAt`, `pinnedAfter` and `pinnedAt` for the centered
spectrum with absolute factor one. This result is conditional on the
indicated geometry, wall tests and action.
