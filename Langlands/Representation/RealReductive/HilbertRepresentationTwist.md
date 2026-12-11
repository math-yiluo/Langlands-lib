# Twisting a Hilbert representation by a continuous real character

Module `Langlands.Representation.RealReductive.HilbertRepresentationTwist`.

Let `π` be a Hilbert representation of a topological group `G` (a continuous representation
`π.action : G →* (V →L[ℂ] V)` on a complex Hilbert space `V`) and let `c : G →* ℝˣ` be a
continuous character. This module defines the twist `c ⊗ π` and proves the facts about it that
are needed to write a basic representation `π_{δ,ν}` with non-unitary exponent as a positive
twist of the unitary representation `π_{δ,η}`, `η` the imaginary part of `ν`. The unitarity
of `π_{δ,η}` for imaginary `η` is the context of Clozel–Delorme, *Le théorème de Paley–Wiener
invariant pour les groupes de Lie réductifs. II* (1990), printed p. 194, where the basic
representations are defined; the twist is derived from it.

## The twist

- `twistAction π c`: the homomorphism `g ↦ c(g) π(g)` into the continuous operators on `V`.
  It is multiplicative because `c` is (`smul_mul_smul_comm`).
- `twist π c hc`: the Hilbert representation on the same space `V` with action `twistAction`.
  Joint continuity of `(g, x) ↦ c(g) π(g) x` follows from continuity of `c` and of `π`.
- `twist_action_apply` (by definition) and `twist_action_eq_of_eq_one`: the twist agrees with
  `π` at every `g` with `c(g) = 1`.
- `ofReal_character_ne_zero`: the complex number `c(g)` is never zero.

## Properties preserved by the twist

- `isIrreducible_twist`: `c ⊗ π` is irreducible exactly when `π` is. A subspace `W` is invariant
  under `c(g) π(g)` exactly when it is invariant under `π(g)`, since `c(g) ≠ 0`
  (`Submodule.smul_mem_iff`); the condition on closed invariant subspaces in
  `HilbertRepresentation.IsIrreducible` is therefore the same for both.
- `centerCharacter c`: the character `z ↦ c(z)` of the centre `Z(G)`, with values in `ℂˣ`, and
  `coe_centerCharacter`.
- `hasCentralCharacter_twist`: if the centre acts on `π` by `ω`, it acts on `c ⊗ π` by
  `centerCharacter c * ω`: `c(z) π(z) v = c(z) ω(z) v`.

For a real reductive group `R` with zero group `⁰G` and maximal compact subgroup `K`, assume
moreover that `c = 1` on `⁰G`.

- `mem_kFiniteVectors_twist`: `c ⊗ π` and `π` have the same `K`-finite vectors. Since
  `K ≤ ⁰G` (`RealReductiveGroup.maximalCompact_le_zeroGroup`), the two `K`-orbits of a vector
  coincide (`mem_kFiniteVectors_iff`).
- `isTempered_twist`: if `π` is tempered for a Haar measure `μ` on `⁰G` (`IsTempered`: unitary on
  `⁰G`, with `K`-finite matrix coefficients in `L^{2+ε}(⁰G)` for every `ε > 0`), then so is
  `c ⊗ π`. On `⁰G` the two actions agree, so unitarity, the `K`-finite vectors and the matrix
  coefficients `g ↦ ⟪v, π(g) w⟫` on `⁰G` are the same.

## Representations isomorphic to a twist

Let `π₀` be a second Hilbert representation and `e : π ≃ₗᵢ[ℂ] π₀` an isometric isomorphism with
`e (π(g) x) = c(g) π₀(g) (e x)`, so that `π ≅ c ⊗ π₀`.

- `twist_intertwining_of_equiv`: if `ι : σ → π₀` is an intertwining isometry, then `e⁻¹ ∘ ι` is
  an intertwining isometry from `c ⊗ σ` to `π`. Applying `e`, both sides become
  `c(g) π₀(g) (ι x)`.
- `hasCentralCharacter_of_equiv`: if the centre acts on `π₀` by `ω`, it acts on `π` by
  `centerCharacter c * ω`.
- `orthogonal_comp_equiv` and `iSup_range_comp_equiv`: composing a family of isometries
  `ι i : σ_i → π₀` with an isometric isomorphism `e : π₀ → π` preserves pairwise orthogonality
  of the ranges (`LinearIsometryEquiv.inner_map_map`) and the property that the ranges span
  the whole space (the range of `e ∘ ι i` is the image of the range of `ι i`, and `e` maps `⊤`
  onto `⊤`).
