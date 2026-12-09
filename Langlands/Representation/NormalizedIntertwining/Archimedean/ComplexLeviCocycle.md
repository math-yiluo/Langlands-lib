# The normalized cocycle over `ℂ` by descent from character blocks

## Main result

`complexNormalizedCocycleFor : NormalizedCocycleFor ℂ complexParameterSystem` is MW 1989
§I.1 (1) for `GL_N(ℂ)`, the complex conjunct of `NormalizedCocycleStatement`. It follows from
`complexNormalizedCocycleAt a hπ σ σ'`, which says
`NormalizedCocycleAt complexParameterSystem a σ σ' π` for every tuple `π` of irreducible
admissible blocks of `GL(ℂ)` of any block shape `B` and all `σ, σ' ∈ S_m`. That is: for
normalized presentations `P₁` of `N(σ, π, ·)`, `Q₁` of `N(σ', σπ, ·)` and `P₃` of
`N(σ'σ, π, ·)`, the cleared composition identity holds at every `s`.

## Auxiliary results

- `blockPermutation_permute_mul` and `singletonPermutation_mul`: the refinement to coordinates
  is multiplicative. `singletonPermutation (σB) σ' * singletonPermutation B σ =
  singletonPermutation B (σ'σ)`.
- `exists_complexLeviFine_presentation`: the character blocks
  `complexLeviFineBlocks B d` of a Levi datum `d` (a character of `ℂˣ` for every coordinate)
  carry a normalized presentation of the refined operator `N(singletonPermutation B σ, ·)`
  whose denominator is nonzero at some refined coarse parameter `singletonParameter B s`.
- `exists_complexLevi_descent`: a normalized presentation `P` of the refined operator on the
  character blocks, regular at `singletonParameter B s`, descends along the Levi quotient maps
  of `ComplexLeviQuotientData π d`. The result is a normalized presentation `R` of
  `N(σ, π, ·)`, regular at `s`. Its value at `s` sends the Levi transform of `f` to the
  permuted Levi transform of `P(singletonParameter B s) f`.
- `complexNormalizedValue_eq`: two normalized presentations of `N(σ, π, ·)` that are regular
  at `t` have the same value at `t` when the normalizing numerator of a Langlands parameter
  of `π` is nonzero at `t`.
- `complexSingleton_value_comp`: on blocks of `GL_1(ℂ)`, the values of regular normalized
  presentations compose. `N(τ', τδ, τt) N(τ, δ, t) = N(τ'τ, δ, t)` on the nose, by
  `complexSingletonNormalizedCocycle` (module `Archimedean/ComplexCharacterCocycle`).

## Proof of `complexNormalizedCocycleAt`

1. **Character data.** Choose Langlands parameters of the `π_i`
   (`exists_complexBlockParameters`) and write them as a Levi datum `d`. The Library theorems
   `exists_complexLeviQuotientData` and `complexPrincipalSeriesBanachExtension` give
   `Q : ComplexLeviQuotientData π d`. So every `π_i` is a distributional quotient of the
   principal series of its characters, and the Levi transform
   `leviDistributionTransform B Q.words Q.coeff Q.measures` maps the induced character blocks
   `δ = complexLeviFineBlocks B d` onto `π` (`ComplexLeviQuotientData.isLeviQuotient`).
   After permutation by `σ`, `Q.permute σ` plays the same role for `σπ`, with the character
   blocks `τδ`, `τ = singletonPermutation B σ` (`complexLeviCharacter_perm`).
2. **Fine presentations.** `exists_complexLeviFine_presentation` gives three presentations:
   `P_f` for `τ` on `δ`, `Q_f` for `τ' = singletonPermutation (σB) σ'` on `τδ`, and `R_f` for
   `singletonPermutation B (σ'σ)` on `δ`. Each is regular at some refined coarse parameter.
3. **An open dense set.** Nine entire functions of `t ∈ ℂ^m` are not identically zero:
   - the denominators of `P₁`, `Q₁(σ·)` and `P₃`;
   - the normalizing numerators of `σ`, of `σ'` at `σt`, and of `σ'σ`;
   - the denominators of `P_f`, `Q_f` and `R_f` at the refined parameters.

   Each of their non-vanishing sets is open and dense, and so is the intersection `U`. By
   `clearedComposition_of_values_on_open`, it suffices to show
   `Q₁(σt) ∘ P₁(t) = P₃(t)` for `t ∈ U`.
4. **Descent at `t`.** `exists_complexLevi_descent` makes three descents:
   - `P_f` gives `R₁` for `σ`;
   - `Q_f` along `Q.permute σ` gives `R₂` for `σ'` at `σt`, using
     `permutedParameter_singletonParameter`;
   - `R_f` gives `R₃` for `σ'σ`.

   `complexNormalizedValue_eq` identifies `P₁(t)`, `Q₁(σt)` and `P₃(t)` with the values of
   `R₁`, `R₂` and `R₃`, since the numerators are nonzero at `t ∈ U`.
5. **Comparison.** Every vector of `I(π, t)` is the Levi transform of some `f` in
   `I(δ, singletonParameter B t)` (`toLinearMap_surjective`). By the three descents,
   `Q₁(σt) P₁(t)` applied to it is the Levi transform of `Q_f P_f f`, and `P₃(t)` applied to
   it is the Levi transform of `R_f f`. The two Levi transforms are the same map: the shapes
   `σ'(σB)` and `(σ'σ)B`, and the permuted Levi data, agree by definition. Finally,
   `Q_f P_f f = R_f f` by `complexSingleton_value_comp` with
   `τ' τ = singletonPermutation B (σ'σ)`.

## Sources

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.1, property (1), printed p. 607. J. Arthur, *Intertwining operators and residues I.
Weighted characters*, J. Funct. Anal. 84 (1989), Theorem 2.1, (R2), printed p. 28, and §3.
The Lean proof takes its own route. It realizes every irreducible admissible block of `GL(ℂ)`
as a distributional quotient of the principal series of its Langlands characters (Library
module `Archimedean/ComplexTemperedLeviDescent`). It then descends the cocycle of the
character blocks along the Levi quotient maps (Library module `Archimedean/LeviNormalizedDescent`).
