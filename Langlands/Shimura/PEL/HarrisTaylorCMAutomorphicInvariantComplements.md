# Invariant complements for fixed-character Harris automorphic forms

Fix a level `U` and a character `χ` of the positive real scalars. Let
`V` be the space of automorphic forms of central character `χ` that
are fixed by the finite-adelic level subgroup. Take a compact component
atlas `S : CMHarrisCompactComponents D C U`.
`cmHarrisAutomorphicCharacterLevelHasInvariantComplements` proves the
Library proposition `automorphicCharacterLevelHasInvariantComplements`
for `V`: every subspace stable under the archimedean stabilizer `K∞`
and under the complexified Lie algebra has a complement stable under
both actions.

This is an algebraic form of the complete reducibility of automorphic
forms on compact quotients. The usual proof decomposes `L²` of the
quotient. Here the finite sum of Haar pairings replaces `L²`, and
elliptic estimates on the compact quotients give the needed
finite-dimensionality.

## Proof

The proof applies `hasInvariantComplements_of_finite_polynomialKernels`.
The form `B` is `cmHarrisAutomorphicComponentPairing`, the sum over
the atlas of the Haar pairings of the restrictions to the compact
components. It is definite by
`cmHarrisAutomorphicComponentPairing_definite`.

`exists_harrisNormOneAdaptedCasimir` gives real directions
`Y₁, …, Y_m` spanning the kernel of the multiplier differential `ν`, and
a subset `J` of indices with `Y_j ∈ Lie(K∞)` for `j ∈ J`. The enveloping
sum of all the squares minus twice the `J`-sum is central. The operator
is `T = ∑ π(1 ⊗ Y_j)²`.

- **Self-adjointness.** Each `π(1 ⊗ Y_j)` is skew-adjoint for `B` by
  `cmHarrisAutomorphicComponentPairing_normOneDirectional`, so its
  square is self-adjoint.
- **Annihilation.** `cmHarrisLevelFormToSmooth` sends a form to its
  underlying smooth adelic function. That function is `K∞`-finite and
  finite under the centre of the enveloping algebra. The embedding is
  injective (`cmHarrisLevelFormToSmooth_injective`) and intertwines the
  Lie actions (`cmHarrisLevelFormToSmooth_lie`), so it carries `T` to
  `smoothHarrisSquareSum` and every polynomial in `T` to the same
  polynomial in `smoothHarrisSquareSum`. Then
  `exists_monic_aeval_smoothHarrisSquareSum` gives a monic polynomial
  killing the form.
- **Finite kernels.** Every monic polynomial in `T` has a
  finite-dimensional kernel, by
  `finiteDimensional_cmHarrisAutomorphic_squareSumKernel`.
- **Stability.** `T` is a polynomial in Lie operators, so it preserves
  every Lie-stable subspace.
- **Group action.** By `harrisKInfinity_compact_mul_scalar`, an element
  `k ∈ K∞` is a norm-one compact element `k₁` times the positive real
  scalar `r = √|ν(k)|`. The scalar acts on `V` by `χ(r)`. Right
  translation by `k₁` commutes with restriction to each component
  (`cmHarrisAutomorphicSmoothRestriction_compact`) and preserves each
  Haar pairing (`harrisUnitaryQuotientHaarPairing_compactAction`). Hence
  `B(kx, ky) = χ(r) · conj(χ(r)) · B(x, y)`.
- **Lie action.** Both sides of the required identity are additive in
  the Lie element, so it suffices to treat `a ⊗ X` with `a ∈ ℂ` and `X`
  real. Write `X = P + (ν(X)/2) Z`, where `P` is the norm-one projection
  `normOneRealLieProjection X` and `Z` generates the positive real
  scalars. On `V`, `Z` acts by a constant `s`, the derivative of `χ`,
  given by `exists_hasDerivAt_automorphicCentralCharacter` applied to a
  nonzero form. If `V = 0` the identity is trivial. Skew-adjointness of
  `P` then gives
  `B(π(a ⊗ X)v, w) = B(v, π(−conj(a) ⊗ P)w) + a (ν(X)/2) s B(v, w)`.
