# The arithmetic composite Fourier kernel: proof

This module proves `ArithmeticFourierKernelCohomologyStatement` of the module
`FourierRealization` (theorem `arithmeticFourierKernelCohomology`). Let `k` be a finite field,
`ℓ ≠ char k` a prime, `Λ = Profinite.padicAlgClRingObj ℓ` and `ψ ≠ 1` an additive character of
`k` with values in `ℚ̄_ℓ`. Write `A`, `A'`, `A''` for three copies of the affine line over `k`
and `Lψ(xx')` for the arithmetic Fourier kernel `arithmeticFourierKernel k ℓ ψ` on `A × A'`.
The statement is an isomorphism of arithmetic bounded constructible complexes on `A × A''`

`Rp₁₃!(p₁₂^* Lψ(xx') ⊗ p₂₃^* Lψ(x'x'')) ≅ σ_* Λ(-1)[-2]`,

where `σ : x ↦ (x, -x)` is the antidiagonal. This is the computation of the composite kernel in
Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), (1.2.2.1) and the proof of Proposition (1.2.2.2),
pp. 141–143, for the line `E = A`.

## The proof

The theorem is the application

`arithmeticFourierKernelCohomologyReduction artinSchreierLineCompactCohomologyVanishing affineLineCompactCohomology`

of three results of the Library.

- `arithmeticFourierKernelCohomologyReduction` (module `FourierKernelConvolution`) proves
  `ArithmeticFourierKernelCohomologyReductionStatement`: the two computations below over
  `Spec k` imply the statement. The product of the two pulled-back kernels is
  `Lψ(p₁₃^*(x + x'') · x')`. Over the open set `x + x'' ≠ 0` its compact pushforward along `p₁₃`
  vanishes, by base change and the vanishing below. Over the antidiagonal `x + x'' = 0` it is
  the compact pushforward of the constant complex along a trivial line bundle, which base change
  identifies with the pullback of the second computation below.
- `artinSchreierLineCompactCohomologyVanishing` (module
  `ArtinSchreierLineCompactCohomologyVanishingProof`) proves
  `ArtinSchreierLineCompactCohomologyVanishingStatement`: the compactly supported cohomology of
  the affine line over `k` with coefficients in the Artin–Schreier sheaf `Lψ(x)` is zero
  (Laumon (1.1.3.4), p. 139).
- `affineLineCompactCohomology` (module `AffineLineCompactCohomologyProof`) proves
  `AffineLineCompactCohomologyStatement`: the compactly supported cohomology of the affine line
  over `k` with constant coefficients is `Λ(-1)[-2]`, as an arithmetic complex on `Spec k`.

All three are theorems about arithmetic complexes over the finite field `k` itself, so the Tate
twist in the conclusion is the arithmetic one. The only axioms used are `propext`,
`Classical.choice` and `Quot.sound`.
