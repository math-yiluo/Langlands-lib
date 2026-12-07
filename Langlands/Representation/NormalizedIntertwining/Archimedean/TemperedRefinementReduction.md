# Reducing tempered holomorphy to the blocks of product presentations

## Statements

Throughout, `F` is a field with `[RCLike F] [MeasurableSpace F]` (in the applications `ℝ` or `ℂ`), `S : ParameterSystem F` is archimedean parameter data for `F` (for example `realParameterSystem` or `complexParameterSystem`), and `Q : (n : ℕ) → Block F n → Prop` is an arbitrary property of blocks of `GL_n(F)`.

- **`TemperedHolomorphyForBlocks F S Q`.** This is the statement of `TemperedHolomorphyFor F S` (module `TemperedHolomorphy`), with "tempered" replaced by `Q`. For every `a ∈ Fˣ`, block shape `B` of `N` and family `π : Blocks F B` such that each `π_i` is irreducible and admissible and satisfies `Q (B.size i) (π i)`, and for every permutation `σ` of the blocks and `s : Fin B.length → ℂ` with `0 ≤ Re(s_i - s_j)` for every `(i, j) ∈ permutationInversions B.length σ`: `N(σ, π, ·)` for `ψ_a` is holomorphic at `s` (`IsNormalizedHolomorphicAt S a σ π s`), and every value `A` with `IsNormalizedValue S a σ π s A` is nonzero.
- **`TemperedProductPresentationsBy F S Q`.** Every block `π` of `GL_n(F)` that is irreducible and admissible and tempered for `S` (`IsTemperedBlock S π`) has a block shape `C` of `n` and a family `δ : Blocks F C` of irreducible admissible blocks satisfying `Q`, with `IsProductPresentation π C δ (fun _ => 0)`. That is, some bijective map of `(𝔤, K)`-modules carries `I(δ, 0) = δ_1[0] × ⋯ × δ_r[0]` onto the `(𝔤, K)`-module of `π`.
- **`refinedPermutation_outer_re_nonneg`.** Let `C : BlockRefinement B`, `σ` a permutation of the blocks of `B`, and `s : Fin B.length → ℂ` with `0 ≤ Re(s_i - s_j)` on `permutationInversions B.length σ`. Let `e = B.flattenBlockEquiv C` and write `i(k) = (e.symm k).1` for the outer block of a flattened block `k`. Then `0 ≤ Re(s_{i(k)} - s_{i(l)})` for every `(k, l)` in `permutationInversions (B.flatten C).length (refinedPermutation B C σ)`.
- **`temperedHolomorphyFor_of_refinedIntertwining`.** For every `Q`, the three hypotheses `RefinedIntertwiningAtPointFor F S` (module `RefinedIntertwiningAtPoint`), `TemperedProductPresentationsBy F S Q` and `TemperedHolomorphyForBlocks F S Q` together imply `TemperedHolomorphyFor F S`.

The intended instance takes for `Q` the tempered discrete-series blocks (`IsTemperedBlock` together with `IsDiscreteSeriesBlock`, module `NormalizingFactor`). Then the second hypothesis is the classical presentation of a tempered representation as an induced representation `δ_1 × ⋯ × δ_r` from discrete series, and the third is MW §I.1 (2) for families of discrete-series blocks. The theorem holds for every `Q`, and this file proves neither hypothesis for any particular `Q`.

## Proof

**The cone lemma.** Let `(k, l)` be an inversion of `refinedPermutation B C σ`. Then `k = e(e.symm k)` and `l = e(e.symm l)`. By `mem_refinedPermutationInversions_iff` (module `RefinementInversions`), the pair of outer blocks `(i(k), i(l))` is an inversion of `σ`, and the hypothesis on `s` applies.

**The reduction.** Let `π` be a family of irreducible admissible tempered blocks, `σ` a permutation and `s` a point of the closed cone. For each block `π_i`, `TemperedProductPresentationsBy` supplies a shape `C i` of `B.size i`, blocks `δ_{i,j}` satisfying `Q`, and a presentation `π_i ≅ I(δ_i, 0)`; `choose` collects them into a refinement `C : BlockRefinement B`. Let `D` be the flattened family `D_k = δ_{i(k), j(k)}` on `B.flatten C`, where `(i(k), j(k)) = e.symm k`. Let `t_k = s_{i(k)} + 0` and `τ = refinedPermutation B C σ`. These are exactly the data that `RefinedIntertwiningAtPointFor` forms from `C`, `δ` and the zero inner exponents `v = 0`.

1. By the cone lemma, `0 ≤ Re(t_k - t_l)` for every inversion `(k, l)` of `τ`. Every `D_k` is irreducible, admissible and satisfies `Q`, so `TemperedHolomorphyForBlocks` makes `N(τ, D, ·)` holomorphic at `t`, with nonzero values.
2. `RefinedIntertwiningAtPointFor` then makes `N(σ, π, ·)` holomorphic at `s`, which is the first half of the conclusion.
3. Let `A` be a value of `N(σ, π, ·)` at `s` and suppose `A = 0`. Holomorphy of `N(τ, D, ·)` at `t` gives a normalized presentation `P'` regular at `t`, and `A' = P'.value t` is a value at `t`. `RefinedIntertwiningAtPointFor` gives bijective maps `T₁`, `T₂` of `(𝔤, K)`-modules with `A'(T₁ f) = T₂(A f) = T₂ 0 = 0` for every `f`. Since `T₁` is surjective, `A' = 0`. This contradicts step 1.

## Source

Mœglin and Waldspurger state §I.1 (2) on p. 607 and prove it on pp. 608–609. Their proof starts from the strict cone (by [B-W], p. 332), factors `N(σ, π, ·)` into operators for elementary symmetries, and treats the nonvanishing by grouping blocks with equal real exponents. The reduction in this file is a derived route and does not appear in the article. It replaces each tempered block by a product of blocks of a smaller class and uses the compatibility of the normalized operators with induction in stages, which the article uses in §I.11, p. 641, and which is the statement `RefinedIntertwiningAtPointFor`. [Mœglin–Waldspurger, Le spectre résiduel de GL(n), Ann. Sci. ÉNS 22 (1989), §I.1, pp. 607–609, and §I.11, p. 641](https://www.numdam.org/articles/10.24033/asens.1595/)
