# Intertwining isometries between irreducible subrepresentations

Module `Langlands.Representation.Unitary.IrreducibleIntertwining`, namespace
`Langlands.Analysis`. It proves two equivalence criteria for irreducible subrepresentations of a
representation of a group by norm-preserving operators on a complex Hilbert space, together with
a few auxiliary facts.

Throughout, `E` is a complex inner product space, `ρ : Representation ℂ H E` is a representation
of a group `H` with `‖ρ h x‖ = ‖x‖` for all `h` and `x`, and
`IsIrreducibleSubrepresentation ρ W` (module `Langlands.Representation.Unitary.DiscretePart`)
says that `W` is a nonzero closed `ρ`-invariant subspace whose only closed `ρ`-invariant
subspaces are `0` and `W`. An equivalence `u : W₁ ≃ₗᵢ[ℂ] W₂` *intertwines the actions* if
`u y = ρ g (u x)` whenever `y = ρ g x`, for `g ∈ H` and `x, y ∈ W₁`; the condition is stated on
elements of `W₁` whose images in `E` are related by `ρ`, so that no restricted action on `Wⱼ` has
to be formed.

## Auxiliary facts

* `isometricOperator ρ hρ h` is `ρ h` as a continuous linear map (it is an isometry), with
  `isometricOperator_apply`.
* `inner_map_eq_inner_inv`: `⟪ρ h x, y⟫ = ⟪x, ρ h⁻¹ y⟫`, since `ρ h` is a linear isometry and
  `ρ h (ρ h⁻¹ y) = y`.
* `inner_starProjection_left_of_mem`, `inner_starProjection_right_of_mem`: for a subspace `W`
  with an orthogonal projection `P_W` and `y ∈ W`, `⟪P_W z, y⟫ = ⟪z, y⟫` and
  `⟪y, P_W z⟫ = ⟪y, z⟫`.
* `starProjection_map_of_invariant`: if `W` is `ρ`-invariant then `P_W (ρ h z) = ρ h (P_W z)`.
  The vector `ρ h (P_W z)` lies in `W`, and `ρ h z - ρ h (P_W z) = ρ h (z - P_W z)` is orthogonal
  to every `w ∈ W` because `⟪ρ h (z - P_W z), w⟫ = ⟪z - P_W z, ρ h⁻¹ w⟫ = 0`; this characterizes
  `P_W (ρ h z)`.
* `eq_bot_or_eq_top_of_isIrreducibleSubrepresentation`: if `W` is an irreducible
  subrepresentation and `U h : W →L[ℂ] W` acts as `ρ h` on `W`, then the only closed
  `U`-invariant subspaces of `W` are `⊥` and `⊤`. A closed invariant `N ≤ W` maps to the closed
  (`W` is closed) invariant subspace `N.map W.subtype` of `E`, contained in `W`, which is `0` or
  `W`.

## Non-orthogonal irreducible subrepresentations are equivalent

`exists_linearIsometryEquiv_of_inner_ne_zero`: let `E` be complete, `W₁`, `W₂` irreducible
subrepresentations of `ρ`, and `B`, `B'` bounded operators on `E` commuting with every `ρ h`,
with `⟪B x, y⟫ = ⟪x, B' y⟫` for all `x, y` (so `B'` is the adjoint of `B`). If
`⟪B x₀, y₀⟫ ≠ 0` for some `x₀ ∈ W₁` and `y₀ ∈ W₂`, then some `u : W₁ ≃ₗᵢ[ℂ] W₂` intertwines the
actions.

The proof follows the standard argument with Schur's lemma.

1. `W₁` and `W₂` are closed, hence complete. Let `U₁ : H →* (W₁ →L[ℂ] W₁)` and
   `U₂ h : W₂ →L[ℂ] W₂` be the restrictions of `ρ`.
2. The compressions `A = P_{W₂} ∘ B ∘ (W₁ ↪ E) : W₁ →L[ℂ] W₂` and
   `A' = P_{W₁} ∘ B' ∘ (W₂ ↪ E) : W₂ →L[ℂ] W₁` intertwine `U₁` and `U₂`, by
   `starProjection_map_of_invariant`, and `⟪A x, y⟫ = ⟪x, A' y⟫` for `x ∈ W₁` and `y ∈ W₂`, by
   the two projection identities.
3. **Schur's lemma.** The operator `A' ∘ A` on `W₁` commutes with every `U₁ h`. The
   representation `U₁` preserves inner products and is topologically irreducible (`W₁` is
   nontrivial, and the last auxiliary fact). The Library's Schur lemma
   `Langlands.Archimedean.exists_eq_scalar_of_unitary_commute` (module
   `Langlands.Representation.Archimedean.UnitaryCommutant`) gives `c₀ ∈ ℂ` with
   `A' ∘ A = c₀ · id`.
4. Hence `⟪A x, A x⟫ = ⟪x, A' A x⟫ = c₀ ⟪x, x⟫`, and taking real parts
   `‖A x‖² = c ‖x‖²` with `c = Re c₀`.
5. `A (x₀) ≠ 0`, since `⟪A x₀, y₀⟫ = ⟪B x₀, y₀⟫ ≠ 0`; so `c > 0` and `‖A x‖ = √c ‖x‖`.
6. `u₀ = (√c)⁻¹ A` is a linear isometry `W₁ → W₂` intertwining `U₁` and `U₂`. Its image in `E`
   is closed (the image of a complete space under an isometry), `ρ`-invariant, nonzero, and
   contained in `W₂`; by irreducibility of `W₂` it is `W₂`. So `u₀` is surjective and
   `u = LinearIsometryEquiv.ofSurjective u₀` is the required equivalence.

## Irreducible subrepresentations of one factor of a commuting product

`exists_linearIsometryEquiv_of_le_of_commute`: let `E` be complete, `ρ` a representation of a
group `G` by norm-preserving operators, and `V` an irreducible subrepresentation of `ρ`. Let
`ι : H →* G` and `κ : K →* G` be homomorphisms with `ι h * κ k = κ k * ι h` for all `h, k`, and
such that every `g ∈ G` is `ι h * κ k` for some `h, k`. Then any two irreducible
subrepresentations `W₁`, `W₂ ≤ V` of `ρ.comp ι` are related by an equivalence
`W₁ ≃ₗᵢ[ℂ] W₂` intertwining the actions of `H`.

Proof. Choose `y₀ ≠ 0` in `W₂`. It suffices to find `k ∈ K` and `x₀ ∈ W₁` with
`⟪ρ (κ k) x₀, y₀⟫ ≠ 0`: then `B = ρ (κ k)` and `B' = ρ (κ k⁻¹)` commute with `ρ (ι h)` (since the
images of `ι` and `κ` commute), satisfy `⟪B x, y⟫ = ⟪x, B' y⟫` by `inner_map_eq_inner_inv`, and
the previous theorem applies to `ρ.comp ι`.

Suppose instead that `ρ (κ k) W₁ ⟂ y₀` for every `k`. Let `S = ⨆ₖ ρ (κ k) W₁` and `M` its
closure. Then:

* `M ≤ V`, since `V` is closed and invariant and contains `W₁`;
* `M ≠ 0`, since `W₁ ≤ M` (take `k = 1`) and `W₁ ≠ 0`;
* `M` is `ρ`-invariant: for `g = ι h * κ k` and `x ∈ W₁`,
  `ρ g (ρ (κ k') x) = ρ (κ (k k')) (ρ (ι h) x)` with `ρ (ι h) x ∈ W₁`, so `ρ g` maps `S` into
  `S ⊆ M`; as `ρ g` is continuous and `M` closed, `ρ g` maps `M` into `M`.

By irreducibility of `V`, `M = V`. But `S ⊆ (ℂ y₀)ᗮ`, which is closed, so `M ⊆ (ℂ y₀)ᗮ`, and
`y₀ ∈ W₂ ⊆ V = M` gives `⟪y₀, y₀⟫ = 0`, contradicting `y₀ ≠ 0`.

## Sources

The argument is the classical proof that two irreducible unitary representations with a nonzero
intertwining operator are unitarily equivalent: G. B. Folland, *A Course in Abstract Harmonic
Analysis*, second edition, CRC Press, 2015 (retained source
`folland-2015-abstract-harmonic-analysis-second`, SHA-256
`c82467bfa77428c32d3e1a5d1cbdc11129511e0c61da2f9d8fbc717776b9e542`), §3.1, printed pp. 76–77:
Proposition 3.4 (the projection onto an invariant subspace commutes with the representation) and
Theorem 3.5 (Schur's lemma) with the proof of part (b) (for an intertwining operator `T`, `T*T` is
a scalar `c`, so `T = 0` or `c^{-1/2} T` is unitary). Here the intertwining operator is the
compression `A` of a bounded operator commuting with the action, and `A' A` plays the role of
`T*T`. The second theorem is a direct consequence, used to compare irreducible subspaces of the
restriction to one factor of a product of two commuting subgroups.
