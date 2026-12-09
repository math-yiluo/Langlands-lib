# Length-additive real composition from permutation invariance of the parameters

This module supplies the real case of the length-additive part of the cocycle relation of Mœglin–Waldspurger (1989), §I.1 (1), printed p. 607: for normalized intertwining operators, `N(τ, σπ, σs) ∘ N(σ, π, s) = N(τσ, π, s)` whenever `ℓ(τσ) = ℓ(τ) + ℓ(σ)`. The normalizing factor `r(w, π, s)` of a normalized presentation is built from a chosen list of Langlands parameters of each inducing block, so the statement compares presentations that may use different parameter lists.

## Statements

- `realNormalizingFactors_eq_of_perm`: if the real parameter lists `ds i` and `es i` agree up to permutation for every block index `i`, then for every block permutation `σ`, every `a : ℝˣ` and every parameter `s`, the normalizing numerator and the normalizing denominator of `σ` (for the character `ψ_a`) computed from `ds` equal those computed from `es`.
- `real_normalized_comp_of_length_additive_of_params_perm`: let `π` be a family of irreducible admissible real blocks such that any two real Langlands parameter lists of each `π i` agree up to permutation. If `ℓ(τσ) = ℓ(τ) + ℓ(σ)` and `P`, `Q`, `R` are normalized presentations (for `ψ_a`) of `σ` on `π`, of `τ` on `σπ` and of `τσ` on `π`, then for every `s`

  `R.den s • Q.num(σs) ∘ P.num s = (P.den s · Q.den(σs)) • R.num s`.

## Proof

The first statement multiplies, over the inversions of `σ`, the pair L-factors and pair ε-factors of the Langlands parameter lists. Both are invariant under permuting either list (`realPairLFactor_perm`, `realPairEpsilon_perm` in `Langlands.LocalFactor.ArchimedeanPairFactor`).

For the second statement, `normalized_comp_on_open_of_length_additive` (module `CocycleChamber`) gives the cleared identity on a nonempty open set once the normalizing numerators and denominators are multiplicative along the length-additive product, for any parameter lists `ds`, `es`, `fs` of `π`, `σπ` and `π`. The first statement replaces the factors of `fs` and `es` by those of `ds` (and of `ds ∘ σ⁻¹`). Multiplicativity for one list is `normalizingNumerator_mul_of_length_additive` and `normalizingDenominator_mul_of_length_additive` (module `CocycleFactors`). Then `cleared_comp_of_nonempty_open` (module `CocycleContinuation`) continues the identity from the open set to all parameters, using admissibility of the blocks.

The hypothesis on the parameter lists holds for all irreducible admissible real blocks by `realLanglandsQuotientUnique`; the module `CocycleAdjacent` applies it there.
