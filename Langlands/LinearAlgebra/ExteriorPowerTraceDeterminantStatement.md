# Alternating traces of exterior powers

The module `Langlands.LinearAlgebra.ExteriorPowerTraceDeterminantStatement` defines the
proposition `Langlands.LinearAlgebra.ExteriorPowerTraceDeterminantStatement`. This file
states the identity and does not prove it.

## Statement

For every commutative ring `R` (universe `u`), every `R`-module `M` (universe `v`) that is
free and finitely generated (`Module.Free R M`, `Module.Finite R M`) and every endomorphism
`A : Module.End R M`,

```
∑_{i = 0}^{d} (-1)^i · tr(Λ^i A) = det(1 - A),        d = Module.finrank R M,
```

where `Λ^i A = exteriorPower.map i A` is the endomorphism of the exterior power
`⋀[R]^i M` induced by `A`, `tr` is `LinearMap.trace R (⋀[R]^i M)` and `det` is
`LinearMap.det`. The sum runs over `Finset.range (d + 1)`; the exterior powers of degree
`i > d` vanish, so the sum could run over any longer range.

`LinearMap.trace` is Mathlib's trace, which is the trace of the matrix in any finite basis
when one exists; `⋀[R]^i M` has the finite basis of the `i`-element subsets of a basis of
`M` (Mathlib's `Module.Basis.exteriorPower`), so the traces here are the usual ones.

## Origin

This is classical linear algebra: the characteristic polynomial expansion
`det(1 + t A) = ∑_i t^i tr(Λ^i A)`, evaluated at `t = -1`. The coefficient of `t^i` is the
sum of the principal `i × i` minors of the matrix of `A`, and that sum is the trace of
`Λ^i A` in the basis of `⋀^i M` by `i`-element subsets of the basis of `M`.

In representation theory it computes the character of the virtual representation
`∑_i (-1)^i Λ^i V` of a group acting on a finite-dimensional space `V`: its value at `k` is
`det(1 - k | V)`. J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*,
Math. Ann. 291 (1991), 607–616, §1, p. 609, works with such virtual representations: his
Proposition 1 identifies `∑_i (-1)^i [Λ^i 𝔭_ℂ]` with a signed tensor square of
`[S⁺] - [S⁻]`, and the character formula displayed before it writes `tr S⁺ - tr S⁻` on the
torus as a product over the positive noncompact roots. In the Library the identity, for
`V = 𝔭⁻`, gives the determinant form of the index density of
`Langlands.RealReductive.IndexDensityStatement`.

## Proof route

Mathlib's `Matrix.coeff_det_one_add_X_smul_eq_sum_minors` expresses the coefficients of
`det(1 + X • M)` as sums of principal minors; with the degree bound
`Polynomial.natDegree_det_X_add_C_le` the polynomial is the finite sum of its coefficients
and can be evaluated at `X = -1`. The trace of `Λ^i A` in the basis
`Module.Basis.exteriorPower` is the sum of its diagonal coefficients, which are the principal
`i × i` minors (`exteriorPower.ιMultiDual_apply_ιMulti`).
