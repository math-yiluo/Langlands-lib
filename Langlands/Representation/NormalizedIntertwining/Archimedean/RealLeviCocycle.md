# The normalized cocycle over `ℝ` by descent from character blocks

## Main result

`realNormalizedCocycleFor : NormalizedCocycleFor ℝ realParameterSystem` is MW 1989 §I.1 (1) for
`GL_N(ℝ)`, the real conjunct of `NormalizedCocycleStatement`. It follows from
`realNormalizedCocycleAt a hπ σ σ'`. That theorem says
`NormalizedCocycleAt realParameterSystem a σ σ' π` for every tuple `π` of irreducible
admissible blocks of `GL(ℝ)` of any block shape `B` and all `σ, σ' ∈ S_m`. That is: for
normalized presentations `P` of `N(σ, π, ·)`, `Q` of `N(σ', σπ, ·)` and `R` of `N(σ'σ, π, ·)`,
all for `ψ_a`, the cleared composition identity holds at every `s`.

## Auxiliary results

- `realRefinementCharacter_permute`: the refinement character at the coordinate
  `(singletonPermutation B σ)⁻¹ q` is the refinement character of the permuted character lists
  `k ↦ cs (σ⁻¹ k)` on the permuted shape at `q`.
- Private lemmas:
  - `singletonPermutation_mul'`: `singletonPermutation (σB) σ' * singletonPermutation B σ =
    singletonPermutation B (σ'σ)`;
  - `NonrealDifferences dss s`: for all blocks `i ≠ j` and entries `x ∈ dss i`, `y ∈ dss j`, the
    effective difference `difference x y (s i - s j)` is nonreal. This set of `s` is open
    (`isOpen_nonrealDifferences`) and nonempty (`nonrealDifferences_nonempty`, with
    `s_i = i (2c + 1) √-1`, where `c` bounds the imaginary parts of all exponents). It is
    stable under permuting the blocks (`nonrealDifferences_permuted`), and it gives the
    hypotheses of the nonvanishing lemmas for every permutation
    (`nonrealDifferences_inversions`);
  - `value_eq_listRatio_smul`: if a normalized presentation `P` and an unnormalized
    presentation `U` satisfy the cleared normalization identity for parameter lists `ds`, and
    both are regular at `s` with nonzero normalizing numerator, then
    `P(s) = (normalizingDenominator / normalizingNumerator)(σ, ds, s) · U(s)`;
  - `fine_parameters_lists`: the induced character blocks `χ.fineBlocks` have the one-entry
    parameters `[character (realRefinementCharacter cs hlen …)]`, when the Levi characters of
    `χ` are the position characters of the lists `cs i`;
  - `fine_composition_value`: on character blocks of `GL_1(ℝ)`, let `X`, `Y`, `Z` be
    unnormalized presentations for `ρ`, `κ` on `ρη`, and `κρ`, regular at the parameters, with
    nonzero normalizing numerators. Then `(r_ρ r_κ) · Y(ρt)(X(t) f) = r_{κρ} · Z(t) f`, where the
    `r` are the normalizing ratios (`normalizationRatio`). The proof normalizes `X`, `Y`, `Z`
    with `normalizePresentation` and applies `realSingletonNormalizedCocycle` and
    `values_comp_of_clearedComposition`.

## Proof of `realNormalizedCocycleAt`

1. **Parameters.** Choose real Langlands parameter lists `dss` of the blocks
   (`exists_realBlockParameters`). The presentations `P`, `Q`, `R` come with parameter lists
   `ds`, `ds'`, `ds₃` and unnormalized presentations `U`, `V`, `W`. By uniqueness of real
   Langlands parameters (`realLanglandsParameter_perm_of_unique` with
   `realLanglandsQuotientUnique`), these lists are permutations of `dss`, of `dss ∘ σ⁻¹` and of
   `dss`. The normalizing factors do not change under such permutations
   (`normalizingNumerator_congr_perm`, `normalizingDenominator_congr_perm`, with
   `realPairLFactor_perm` and `realPairEpsilon_perm`). So all three identities are written with
   `dss`.
2. **Levi quotients.** Let `cs i` be the concatenated ordered characters of `dss i`. By
   `exists_realParameterLeviQuotient` (module `Archimedean/RealRefinementQuotient`) there are
   Levi characters `χ` with characters given by `cs` and distribution data `D` such that the
   Levi transform maps `χ.fineBlocks` onto `π`. Permuting by `σ` (`IsCommonRealLeviQuotient.permute`,
   `RealLeviCharacters.permuted_fineBlocks`) gives the Levi quotients for `σπ`, and for
   `σ'(σπ)` and `(σ'σ)π`. Let `ρ = singletonPermutation B σ`,
   `κ = singletonPermutation (σB) σ'` and `ρ₃ = singletonPermutation B (σ'σ)`, so
   `κρ = ρ₃`. Let `e` be the characters of the coordinates. The Library theorem
   `realUnnormalizedPresentationExistence` gives unnormalized presentations `X`, `Y`, `Z` of the
   refined operators for `ρ`, `κ` and `ρ₃` on the character blocks.
3. **An open set.** The denominators of `P`, `Q(σ·)`, `R`, `U`, `V(σ·)`, `W` and of `X`, `Y`,
   `Z` at the refined parameters are not identically zero. So the set where none vanishes is
   open and dense (`openDense_den`, `regularLocus_permuted`, `restricted_den_openDense`,
   `openDense_inter`). Its intersection with the open nonempty set `NonrealDifferences dss` is
   open and nonempty. By `clearedComposition_of_values_on_open`, it suffices to show
   `Q(σs) ∘ P(s) = R(s)` for `s` in this set.
4. **Nonvanishing at `s`.** The normalizing factors of `dss` for `σ`, of `dss ∘ σ⁻¹` for `σ'` at
   `σs`, and of `dss` for `σ'σ` are nonzero (`normalizingFactors_ne_zero_of_nonreal_lists`).
   So are those of the refinements at the refined parameters
   (`refinementNormalizingFactors_ne_zero`, with `realRefinementCharacter_permute` for `κ`).
5. **Squares.** `value_quotient_square` (from `RealDiscreteAdjacentInverse`) says that the
   Levi quotient maps intertwine `X` with `U`, `Y` with `V`, and `Z` with `W`. Every vector of
   `I(π, s)` is the Levi transform of some `f` (`toLinearMap_surjective`). By
   `value_eq_listRatio_smul` and the squares, `Q(σs) P(s)` applied to it is the permuted Levi
   transform of `c_σ c_{σ'} · Y(ρt)(X(t) f)`, and `R(s)` applied to it is the Levi transform
   of `c_{σ'σ} · Z(t) f`. Here `t = singletonParameter B s` and the `c` are the coarse
   normalizing ratios. The two Levi transforms are the same map, since `σ'(σB) = (σ'σ)B` and
   the permuted distribution data agree by definition.
6. **Scalars.** Let `g(i, j) = realListSwapScalar a (dss i) (dss j) (s i - s j)` and `h(i, j)` the
   same scalar for the character lists `(cs i).map character`. By `normalizingRatio_eq_prod`
   and `normalizationRatio_refinement_eq`, the coarse ratios `c_σ, c_{σ'}, c_{σ'σ}` are the
   products of `g` over the inversions, and the refined ratios `r_ρ, r_κ, r_{ρ₃}` are the
   products of `h`. Since the differences at `s` are nonreal and the weights in `dss` are
   positive, `realListSwapScalar_refine` gives `g(i, j) g(j, i) = h(i, j) h(j, i)` for
   `i ≠ j`. So `prod_permutationInversions_cross` gives
   `r_{ρ₃} · c_σ c_{σ'} = c_{σ'σ} · r_ρ r_κ`.
7. **Conclusion.** `fine_composition_value` gives `(r_ρ r_κ) · Y(ρt)(X(t) f) = r_{ρ₃} · Z(t) f`.
   Since `r_{ρ₃} ≠ 0`, this and step 6 give
   `c_σ c_{σ'} · Y(ρt)(X(t) f) = c_{σ'σ} · Z(t) f`. Apply the common Levi transform.

## Sources

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.1, property (1), printed p. 607. J. Arthur, *Intertwining operators and residues I.
Weighted characters*, J. Funct. Anal. 84 (1989), Theorem 2.1, (R2), printed p. 28, and §3.
The Lean proof takes its own route. It realizes every irreducible admissible block of `GL(ℝ)`
as a quotient of the principal series of the ordered characters of its Langlands parameter
(module `Archimedean/RealRefinementQuotient`). It then descends the cocycle of the character
blocks of `GL_1(ℝ)` (`realSingletonNormalizedCocycle`) along the Levi quotient maps. The
normalizing scalars of the character blocks and of the given blocks differ, but their defects in
the cocycle relation agree at generic parameters (module `Archimedean/RealRefinementScalars`).
