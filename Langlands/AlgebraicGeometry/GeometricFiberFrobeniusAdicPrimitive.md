# Continuous ℓ-adic Frobenius primitives on a split geometric fibre

For a scheme \(X\) over a finite field with geometric-fibre projection
\(p\colon\bar X\to X\) and a morphism \(s\colon X\to\bar X\),
`Langlands.ProEtale.GeometricFiberFrobeniusAdicPrimitive` says that each locally
finite continuous \(\overline{\mathbf Q}_{\ell}\)-valued function \(a\) on
\(\bar X\) is of the form \(b\circ\operatorname{Fr}-b\), where \(b\) is locally
finite and vanishes on \(s\). The theorem
`exists_locallyFiniteFunctions_primitive_geometricFiber` proves this for prime
\(\ell\), quasi-compact and quasi-separated \(X\), and a section \(s\) of \(p\).
Local finiteness is the Weil definition in which the values locally span a
finite-dimensional \(\mathbf Q_\ell\)-vector space.

For the ring of integers \(\mathcal O_E\) of a finite subextension \(E\),
reduce a continuous function modulo each \(\ell^n\). These functions are locally
constant and killed by \(\ell^n\), so the
[torsion primitive theorem](GeometricFiberFrobeniusTorsionPrimitive.md) gives
normalized primitives. Their normalization implies compatibility under
reduction. The theorem `exists_integersModPowMk_eq` lifts the compatible
residues pointwise, and `isInducing_integersModPowMk` gives continuity of the
lift. Joint injectivity of the reduction maps verifies normalization and the
difference equation.

The geometric fibre is quasi-compact. Hence \(a\) takes values in a finite
subextension \(E\) by `mem_finiteIntermediateFieldValued_of_mem_locallyFiniteFunctions`.
Its norm is bounded by compactness, so multiplying by a sufficiently large
power of \(\ell\) gives a continuous \(\mathcal O_E\)-valued function. Solve the
integral equation and divide the solution by that power. The resulting
function is continuous and takes values in \(E\).

The coefficient reductions and finite-subextension criterion are from
`WeilConjectures.NumberTheory.Padics.IntegersModPow` and
`WeilConjectures.SixFunctors.ProEtale.Adic.ConstantSheafColimit` at
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
