# Differentials of finite-dimensional representations of `K`

Module `Langlands.Representation.RealReductive.KTypeDifferential`.

Let `R` be a linear real reductive group with maximal compact subgroup `K = R.maximalCompact`
and complexified Lie algebra `𝔨_ℂ = R.harishChandraPair.kAlgebra` of `K`. A representation
`σ_K` of `K` on a complex vector space `E` has differential `σ : 𝔨_ℂ → End E`
(`R.IsKTypeDifferential σK σ`) when its matrix coefficients `k ↦ ℓ(σ_K(k) e)` are continuous
and, along every curve `γ` in `K` with tangent vector `X ∈ 𝔨_ℂ` at `0`
(`R.IsPairTangent γ X`), `t ↦ ℓ(σ_K(γ(t)) e)` has derivative `ℓ(σ(X) e)` at `0`. This module
proves the standard properties of such a differential: it is `Ad(K)`-equivariant,
`K`-stable subspaces are `𝔨_ℂ`-stable, and the differential restricts to `K`-stable
subspaces.

## Restriction to stable subspaces

For a group `K`, a complex Lie algebra `L` and a complex vector space `E`:

- `restrictRepresentation σK U hU`: the restriction of a representation `σ_K` of `K` on `E` to
  a subspace `U` with `σ_K(k) U ⊆ U` for all `k`; its value at `k` is `σ_K(k)` restricted to
  `U` (`coe_restrictRepresentation_apply`).
- `restrictLieHom σ U hU`: the restriction of a Lie algebra map `σ : L → End E` to a subspace
  `U` with `σ(X) U ⊆ U` for all `X` (`coe_restrictLieHom_apply`).

The universal enveloping algebra `U(L)` acts on `E` through `UniversalEnvelopingAlgebra.lift ℂ σ`.
Three lemmas pass from `L` to `U(L)`, each by induction on `u ∈ U(L)` over scalars, generators
`X ∈ L`, products and sums (`InfinitesimalCharacter.envInduction`):

- `lift_apply_mem`: a `σ(L)`-stable subspace is `σ(u)`-stable for every `u ∈ U(L)`;
- `coe_lift_restrictLieHom_apply`: on a stable subspace `U`, the action of `u` through the
  restricted map is the restriction of `σ(u)`;
- `lift_intertwine`: if an endomorphism `A` of `E` satisfies `A σ(X) = σ(α₀ X) A` for
  `X ∈ L`, and `α` is an algebra endomorphism of `U(L)` with `α(X) = α₀(X)` on `L`, then
  `A σ(u) = σ(α u) A` for every `u ∈ U(L)`.

## Properties of a differential

- `mem_of_forall_isPairTangent`: a complex subspace of `𝔨_ℂ` that contains every tangent
  vector `X` of a curve in `K` is all of `𝔨_ℂ`. This is the statement that tangent vectors span
  `𝔨_ℂ` (`HarishChandraPair.IsCompatible.kAlgebra_le_span_tangent`, for the compatible pair
  `R.harishChandraPair`, `R.harishChandraPair_isCompatible`).
- `IsKTypeDifferential.map_apply_conj`: `σ_K(k) σ(X) e = σ(Ad(k) X) σ_K(k) e` for `k ∈ K`,
  `X ∈ 𝔨_ℂ` and `e ∈ E`, with `Ad(k) X = R.harishChandraPair.kAdLieHom k X`.
- `IsKTypeDifferential.apply_mem`: if `U` is `σ_K(K)`-stable, then `σ(X) U ⊆ U` for every
  `X ∈ 𝔨_ℂ`.
- `IsKTypeDifferential.restrict`: if `U` is `σ_K(K)`-stable, the restricted representation
  `restrictRepresentation σK U hU` and the restricted differential (defined by `apply_mem`)
  again satisfy `IsKTypeDifferential`.

## Proofs

**Equivariance (`map_apply_conj`).** The set of `X ∈ 𝔨_ℂ` for which the identity holds for
every `e` is a complex subspace, so by `mem_of_forall_isPairTangent` it suffices to treat a
tangent vector `X` of a curve `γ`. The conjugated curve `t ↦ k γ(t) k⁻¹` has tangent vector
`Ad(k) X` (`HarishChandraPair.IsCompatible.tangent_conj`). For a linear functional `ℓ`,

`ℓ(σ_K(k γ(t) k⁻¹) σ_K(k) e) = (ℓ ∘ σ_K(k))(σ_K(γ(t)) e)`,

and the definition of a differential computes the derivative at `0` of the left side as
`ℓ(σ(Ad(k) X) σ_K(k) e)` and of the right side as `ℓ(σ_K(k) σ(X) e)`. Derivatives are unique,
so the two values agree for every `ℓ`, hence the vectors agree.

**Stability (`apply_mem`).** Again the set of `X` with `σ(X) U ⊆ U` is a subspace, and it
suffices to take a tangent vector `X` of a curve `γ`. Let `e ∈ U` and let `φ` be a linear
functional on `E / U`. Then `t ↦ φ([σ_K(γ(t)) e])` is identically zero because `U` is
`K`-stable, so its derivative `φ([σ(X) e])` at `0` is zero. As this holds for every `φ`, the
class of `σ(X) e` in `E / U` is zero, that is `σ(X) e ∈ U`.

**Restriction (`restrict`).** A linear functional `ℓ` on `U` extends to a linear functional
`ℓ'` on `E` (`LinearMap.exists_extend`). The matrix coefficients and derivatives of the
restricted pair are those of `(σ_K, σ)` for `ℓ'`, so both conditions of `IsKTypeDifferential`
follow from those of `(σ_K, σ)`.
