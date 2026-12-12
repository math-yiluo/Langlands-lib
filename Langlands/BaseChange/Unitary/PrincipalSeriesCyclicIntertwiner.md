# The canonical action of a cyclic generator on unramified principal series

Module: `Langlands.BaseChange.Unitary.PrincipalSeriesCyclicIntertwiner`.

Let `σ : CyclicBorelAction B` be a cyclic action on Borel data `B` of a locally compact group
`G` (module `SimilitudeSphericalSeparation`) whose automorphism `θ = σ.automorphism` is
continuous, and let `χ` be an unramified character of the torus with `χ ∘ θ = χ`. Then
`f ↦ f ∘ θ⁻¹` is an automorphism of the normalized principal series `I(χ) = B.principalSeries χ`
intertwining `I(χ)` with its twist by `θ`, of order dividing the degree of `σ`. This is the
canonical extension of `I(χ)` to the semidirect product of `G` with the cyclic group used in
the definition `σ.IsCanonical`. The module constructs it and shows that it fixes the
normalized spherical vectors.

## Continuity and the half-modulus

- `continuous_mulAut_pow`, `continuous_symm_of_pow_eq_one`: the inverse of a continuous
  automorphism of finite order is continuous.
- `restrictContinuousMulEquiv`: the restriction of a homeomorphic automorphism to a preserved
  subgroup, as a homeomorphic automorphism.
- `closedRestrictCharacter_map`: a homeomorphic automorphism `θ` preserving a closed subgroup
  `U` and a subgroup `M` normalizing it preserves the Haar modulus of the conjugation action
  of `M` on `U`: conjugation by `θ(m)` is the conjugate by `θ|_U` of conjugation by `m`, and
  the Haar character of an automorphism is multiplicative (`mulEquivHaarChar_trans`).
- `halfModulus_map`: consequently `θ` preserves the half-modulus `B.borel.halfModulus`.

## Transport and the canonical intertwiner

- `transportFunction φ … χ … f` is the principal-series function `g ↦ f(φ g)` for an
  automorphism `φ` preserving the radical, the torus, the half-modulus and `χ`
  (`eval_transportFunction`); `principalSeries_ext` identifies principal-series functions with
  equal values.
- `canonicalLinearEquiv σ hc χ hχ` is the linear automorphism `f ↦ f ∘ θ⁻¹`, with inverse
  `f ↦ f ∘ θ`; `canonicalLinearEquiv_pow_apply` computes its powers.
- `canonicalIntertwiner σ hc χ hχ : σ.Intertwiner (B.principalSeries χ)`: it intertwines
  right translation by `g` with right translation by `θ(g)`, and its `degree`-th power is the
  identity since `θ ^ degree = 1`.
- `canonicalIntertwiner_isCanonical`: `(A f)(g) = f(θ⁻¹ g)`, i.e. `σ.IsCanonical A`.
- `canonicalIntertwiner_spherical`: if `G = U M K` with `K` the level, then `A` fixes every
  normalized spherical vector: both `f` and `A f` are `K`-invariant, and on `U M` they agree
  because `θ` preserves `U`, `M`, the half-modulus and `χ`.

## Provenance

The principal series induced from a character `χ` invariant under the generator extends to
the semidirect product with the cyclic group by `f ↦ f ∘ θ⁻¹`; Labesse uses this extension in
the twisted trace formula for unramified base change (Duke Math. J. 61, 1990,
Propositions 7′ and 9). The invariance of the half-modulus under automorphisms is derived from
the Haar character of continuous group automorphisms in Mathlib.
