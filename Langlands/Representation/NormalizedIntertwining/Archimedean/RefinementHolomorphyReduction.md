# Archimedean refinement holomorphy from the pointwise comparison

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementHolomorphyReduction`.

## Results

- `refinementHolomorphyFor_of_refinedIntertwiningAtPointFor`: for an archimedean field `F`
  (`RCLike F`) with a parameter system `S`, `RefinedIntertwiningAtPointFor F S` implies
  `RefinementHolomorphyFor F S`.
- `refinementHolomorphy_of_refinedIntertwiningAtPoint`: `RefinedIntertwiningAtPointStatement`
  implies `RefinementHolomorphyStatement`, applying the first result to `ℝ` with
  `realParameterSystem` and to `ℂ` with `complexParameterSystem`.

Both statements are those of the modules
`Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPoint` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementHolomorphy`. The first
compares, at one point, the normalized operator `N(σ, π, ·)` of blocks `π_i` presented as
products `ρ_{i,1}[v_{i,1}] × ⋯ × ρ_{i,r_i}[v_{i,r_i}]` with the operator `N(τ, ρ', ·)` of the
flattened blocks `ρ'` at the parameter `s'` (`s'_{(i,k)} = s_i + v_{i,k}`), for the permutation
`τ = refinedPermutation B C σ` that moves the list of pieces of block `i` whole to the place
`σ i`. The second is the refinement step in the proof of Mœglin–Waldspurger, Proposition I.10
(printed p. 639).

## Proof

Fix the data of `RefinementHolomorphyFor F S` and a permutation `σ` of the blocks, and apply
the hypothesis on the flattened blocks to `τ = refinedPermutation B C σ`: `N(τ, ρ', ·)` is
holomorphic at `s'` and all its values there are nonzero.

- Holomorphy. `RefinedIntertwiningAtPointFor F S`, applied to the same data, `σ`, `s` and the
  holomorphy of `N(τ, ρ', ·)` at `s'`, gives that `N(σ, π, ·)` is holomorphic at `s`.
- Nonvanishing. A presentation of `N(τ, ρ', ·)` regular at `s'` gives a value `A'` of
  `N(τ, ρ', ·)` at `s'`. Let `A` be a value of `N(σ, π, ·)` at `s` and suppose `A = 0`. The
  pointwise comparison gives bijective maps of `(𝔤, K)`-modules `T₁ : I(π, s) → I(ρ', s')` and
  `T₂ : I(σπ, σs) → I(τρ', τs')` with `A'(T₁ f) = T₂(A f)` for every `f`. Every vector of
  `I(ρ', s')` is `T₁ f` for some `f`, and `A'(T₁ f) = T₂(0) = 0`; so `A' = 0`, contradicting
  the hypothesis.

Only the permutation `τ` of the hypothesis is used, and only the surjectivity of `T₁` and the
linearity of `T₂`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.10, printed p. 639: "un argument facile, déjà donné en I.8, montre que le
comportement de `N(σ, π, ·)` en `s` est le même que celui de `N(σ', J, ·)` en `0`"
(`moeglin-waldspurger-1989-residual-spectrum`). This module derives the holomorphy and
nonvanishing in that sentence from the pointwise comparison; the comparison itself is the
statement `RefinedIntertwiningAtPointStatement`, which this module takes as a hypothesis and
does not prove. The theorem `refinedIntertwiningAtPoint` of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointProof`
proves it, and the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.RefinementHolomorphyProof`
combines the two.
