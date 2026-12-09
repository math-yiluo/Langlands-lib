# Archimedean holomorphy and nonvanishing through block refinement: the proof

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementHolomorphyProof`,
namespace `Langlands.NormalizedIntertwining.Archimedean`.

## Statement

`refinementHolomorphy : RefinementHolomorphyStatement` proves the statement of the module
`Archimedean.RefinementHolomorphy`, over `ℝ` with `realParameterSystem` and over `ℂ` with
`complexParameterSystem`. Let `a ∈ Fˣ`, let `π_1, …, π_m` be irreducible admissible blocks of a
block shape `B`, and for each `i` let `C_i` be a block shape of the size of `π_i`, with
irreducible admissible blocks `ρ_{i,1}, …, ρ_{i,r_i}` and real exponents `v_{i,k}` such that
`π_i` is presented as the product `ρ_{i,1}[v_{i,1}] × ⋯ × ρ_{i,r_i}[v_{i,r_i}]`
(`IsProductPresentation`). Let `ρ'` be the flattened family of all `ρ_{i,k}` and, for a
parameter `s`, let `s'` be the refined parameter with `s'_{(i,k)} = s_i + v_{i,k}`. All
normalized operators are taken for the additive character `ψ_a`. If the normalized operator
`N(τ, ρ', ·)` is holomorphic at `s'` with all its values there nonzero for every permutation `τ`
of the flattened blocks, then `N(σ, π, ·)` is holomorphic at `s` with all its values there
nonzero for every permutation `σ` of the blocks `π_i`. This is the refinement
step in the proof of Mœglin–Waldspurger 1989, Proposition I.10 (printed p. 639).

## Proof

The theorem is one application of the reduction

`refinementHolomorphy_of_refinedIntertwiningAtPoint : RefinedIntertwiningAtPointStatement →
RefinementHolomorphyStatement`

of the module `Archimedean.RefinementHolomorphyReduction` to the theorem
`refinedIntertwiningAtPoint : RefinedIntertwiningAtPointStatement` of the module
`Archimedean.RefinedIntertwiningAtPointProof`.

The reduction works field by field. For a permutation `σ` of the blocks it specializes the
hypothesis on the flattened family at `τ = refinedPermutation B C σ`, the permutation that moves
the pieces of block `i` together to the place `σ i`. The pointwise comparison
`refinedIntertwiningAtPoint`, applied to `σ` and the holomorphy of `N(τ, ρ', ·)` at `s'`, gives
the holomorphy of `N(σ, π, ·)` at `s`. It also gives, for each value `A` of `N(σ, π, ·)` at `s`
and the value `A'` of `N(τ, ρ', ·)` at `s'` of a presentation regular there, bijective maps of
`(𝔤, K)`-modules `T₁`, `T₂` with `A' ∘ T₁ = T₂ ∘ A`. If `A` were zero, then, since `T₁` is
surjective and `T₂` is linear, `A'` would be zero, against the hypothesis on `τ`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.10, printed p. 639, the sentence "un argument facile, déjà donné en I.8, montre que le
comportement de `N(σ, π, ·)` en `s` est le même que celui de `N(σ', J, ·)` en `0`", with the
comparison of §I.11, printed p. 641, and §I.2 (5), printed p. 609
(`moeglin-waldspurger-1989-residual-spectrum`).
