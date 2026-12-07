# Reduction of the archimedean unnormalized adjoint identity to block matrix coefficients

This module states `UnnormalizedAdjointReductionStatement`, the implication

```
BlockMatrixCoefficientStatement → UnnormalizedAdjointStatement
```

between two propositions of the Library, and proves neither the implication nor its two sides.

- `UnnormalizedAdjointStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs`) is the adjoint
  identity of the unnormalized intertwining integrals of `GL_N(F)`, `F = ℝ` and `F = ℂ`, on a cone
  `c < Re(s_i − s_j)`, `(i, j) ∈ inv(σ)`: `∫_K H(g(k), (A f)(k)) dk = ∫_K H₀((A' g)(k), f(t k)) dk`
  for the intertwining integral `A` of `σ` at `s`, the intertwining integral `A'` of `σ⁻¹` at
  `−σs̄`, and `t = w_{σ⁻¹} w_σ`. It is the property behind Mœglin–Waldspurger (1989), §I.1 (4),
  printed p. 607, which is stated there for the normalized operators.
- `BlockMatrixCoefficientStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients`) asks, for
  every irreducible admissible block of `GL_n(ℝ)` and `GL_n(ℂ)` with a positive definite
  `K`-invariant form `h` skew under `𝔤𝔩_n(F)`, that `h(u, ·)` be an integral `Λ_θ` over finitely
  many right `K`-orbits on the `K`-finite functions, and that these integrals, evaluated on right
  translates, be Hermitian symmetric and bounded by the norms of `h`, as matrix coefficients of a
  unitary representation are.

## Mathematical content

The implication is internal to the Library: it combines the two statements above with the
integration theory of `GL_N(F)`, and no source states it in this form. The intended argument
runs as follows.

1. By (i) of `BlockMatrixCoefficientStatement`, multiplied over the blocks, `H(g(k), ·)` agrees on
   the algebraic tensor product of the `K`-finite functions of the blocks with an integral over
   finitely many orbits of the compact subgroup of the Levi factor. `UnnormalizedAdjointStatement`
   assumes that `(A f)(k)` lies in that tensor product, so the orbit integral may be applied to
   it.
2. The orbit integral is exchanged with the intertwining integral over `N_σ`. The integrand
   involves the values of `f` at right `K`-translates, whose span is finite-dimensional because
   `f` is `K`-finite, and the intertwining integrals of these translates converge.
3. This writes the left side as `∫_K ∫_{N_σ} Ψ(w_σ⁻¹ n(x) k) dx dk`, where `Ψ(z)` pairs the value
   of `g` at `w_σ z` with the value of `f` at `z` through the orbit integrals; by (ii) the pairing
   does not depend on the choice of the orbit integrals. (ii) and the Hermitian symmetry of `H₀`
   on the tensor product write the right side as the reverse iterated integral of the same `Ψ`.
4. `Ψ` is left covariant under the common Levi subgroup of the two parabolic subgroups and
   invariant under their common radical. By (iii) it is bounded by the product of the two
   inducing characters, which makes both iterated integrals converge on a cone whose constant
   does not depend on `f` and `g`. An archimedean exchange lemma for such functions, the
   counterpart of `Langlands.NormalizedIntertwining.integral_exchange_weylCoordinates` (module
   `Langlands.Representation.NormalizedIntertwining.WeylCovariantExchange`, for a
   non-archimedean field), equates the two iterated integrals.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  §I.1 (4), printed p. 607: the adjoint property of the intertwining operators that
  `UnnormalizedAdjointStatement` formalizes for the unnormalized integrals.
