# Transport of orbital integrands along unit group isomorphisms

Let `A`, `A'` be topological rings and `Θ : Aˣ ≃ₜ* A'ˣ` an isomorphism of topological groups that
carries the conjugation centralizer of `X ∈ A` onto that of `X' ∈ A'`. Let test functions `f` on
`A` and `f'` on `A'` satisfy `f(g⁻¹ X g) = f'(Θ(g)⁻¹ X' Θ(g))` for every unit `g`. This module
shows that all ingredients of the orbital integrals at `X` and `X'` correspond under `Θ`.

## Main theorems

- `orbitalIntegrand_cosetHomeomorph`: the orbital integrand of `f'` at `X'`, composed with the
  homeomorphism of coset spaces `cosetHomeomorph Θ` induced by `Θ`, is the orbital integrand of
  `f` at `X`.
- `integral_orbitalIntegrand_map_cosetHomeomorph`: the integral of the orbital integrand of `f`
  for a quotient measure `ν` equals the integral of that of `f'` for `ν.map (cosetHomeomorph Θ)`.
- `integrable_orbitalIntegrand_map_cosetHomeomorph_iff`: the same for integrability.
- `isCompatible_map_cosetHomeomorph`: a compatible triple `(μ, μ_C, ν)` of an ambient Haar measure,
  a centralizer measure and a quotient measure for `X` is carried to the compatible triple
  `(μ.map Θ, μ_C.map Θ, ν.map (cosetHomeomorph Θ))` for `X'`.

## Proofs

The first statement is the hypothesis on `f` and `f'` evaluated at coset representatives. The
second and third follow from the change of variables formula for the image measure under a
homeomorphism (a measurable equivalence). Compatibility is transported with the Library's
quotient measure transport along group isomorphisms (module `QuotientMeasureEquiv`).

## Origin

Elementary measure theory; used to move orbital integrals on commutants between isomorphic
models of the same algebra.
