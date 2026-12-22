# Descent of associated cocharacters to the connected fixed group

The module `Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacterReduction` states one
proposition, `FixedNegativeCentralizerCocharacterReductionStatement`, and proves nothing:

```
AssociatedCocharacterDataStatement → AmbientBracketSurjectivityStatement →
  FixedNegativeCentralizerCocharacterStatement
```

with the three propositions of the modules `Langlands.Endoscopy.Weighted.AssociatedCocharacterData`,
`Langlands.Endoscopy.Weighted.AmbientBracketSurjectivity` and
`Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacter`, at the same universe level.

## Meaning

The first hypothesis gives, over a separable closure `L` of the finite field `k`, a cocharacter
`φ` of `G_L` with the properties of a cocharacter associated to `X_L` (Jantzen, *Nilpotent orbits
in representation theory*, §5.3). The second gives, for any cocharacter `ν` over a field for which
`X` has weight `2` and no negative centralizer, the surjectivity of `ad X` from `ν`-weight `i` onto
`ν`-weight `i + 2` for `i ≥ 1`. The conclusion is a cocharacter defined over `k`, with values in the
connected fixed group `G₀ = C°` of a tame action of `μ_m`, for which a nilpotent element `X` of a
grade has weight `2` and no negative centralizer.

## Mathematical route

The implication holds by the following argument, which this file does not formalize.

1. *A `μ_m`-fixed choice.* For `ζ ∈ μ_m(L)` the automorphism `θ_ζ` of `G_L` scales `X_L`, so by the
   third property of `IsAssociatedCocharacterData` it maps `φ` to `Int(u_ζ) ∘ φ` with `u_ζ` in the
   unipotent radical `U(φ)(L)`, unique because `U(φ) ∩ Z_G(φ) = 1`. The `u_ζ` form a 1-cocycle of
   the finite group `μ_m(L)` of order prime to `p`. Inducting along the weight filtration of
   `U(φ)(L)`, whose successive quotients are subgroups of `L`-vector spaces and hence uniquely
   `m`-divisible, and moving the base point at each step makes the cocycle trivial. This gives
   `φ₀ = Int(w) ∘ φ` with `w ∈ U(φ)(L)` fixed by `μ_m(L)`. Such a `φ₀` factors through `G₀,L`.
2. *Descent to `k`.* Within `G₀`, the family `P_{G₀}(φ₀)(L) · φ₀` is stable under its parabolic
   subgroups and, by the fourth property and the uniqueness in step 1, under `Gal(L/k)`. It has at
   most one member in each maximal torus, by the limit retraction `P(φ₀) → Z(φ₀)`. The Library's
   `exists_cocharacter_baseChange_mem_of_optimal_properties` then gives a member `φ₁` defined over
   `k`.
3. *Homogeneity.* `X` lies in `𝔤(≥ 2; φ₁)`. Its weight-`2` component `X₂` lies in the same grade
   and has no negative centralizer for `φ₁`. The second hypothesis, projected to the grades, gives
   the surjectivity of `ad X₂` from `Lie(G₀)(i; φ₁)` onto the weight-`(i + 2)` part of the grade
   for `i ≥ 1`. Successive approximation along the rational weight filtration of `U_{G₀}(φ₁)(k)`
   gives `v ∈ U_{G₀}(φ₁)(k)` with `Ad(v) X₂ = X`, and `χ = Int(v) ∘ φ₁` is the required
   cocharacter.
