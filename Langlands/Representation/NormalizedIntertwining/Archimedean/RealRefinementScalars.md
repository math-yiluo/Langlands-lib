# Normalizing scalars of real Levi blocks refined to their parameter characters

The normalized operator is a scalar multiple of the unnormalized one:
`N(σ, π, s) = (normalizingDenominator / normalizingNumerator)(σ, s) · M(σ, π, s)`. This module
computes the scalar for blocks with real Langlands parameter lists, and for the refinement of
those blocks to their ordered characters. It then compares the two scalars. Write
`inv σ = permutationInversions m σ` for the set of pairs `(i, j)` with `i < j` and
`σ j < σ i`.

## Products over inversions of a composite permutation

For a commutative monoid `M` and `g : Fin m × Fin m → M`, write
`G_σ = ∏_{(i,j) ∈ inv σ} g(i, j)`, and `G'_{σ'} = ∏_{(k,l) ∈ inv σ'} g(σ⁻¹ k, σ⁻¹ l)` for `σ'`
acting on the indices permuted by `σ`.

- `prod_permutationInversions_permuted`: `G'_{σ'}` is the product of `g` over the pairs
  `(i, j)` with `σ i < σ j` and `(σ'σ) j < (σ'σ) i`.
- `prod_permutationInversions_mul`: `G'_{σ'} · G_σ = G_{σ'σ} · D`, where the defect `D` is the
  product of `g(i, j) g(j, i)` over the pairs of `inv σ` that are not in `inv (σ'σ)`.
- `prod_permutationInversions_cross`: suppose `g` and `h` have the same products
  `g(i, j) g(j, i) = h(i, j) h(j, i)` on the pairs of `inv σ` that are not in `inv (σ'σ)`. Then
  `G'_{σ'} · G_σ · H_{σ'σ} = H'_{σ'} · H_σ · G_{σ'σ}`. This is the cocycle relation for the
  quotient of the two products, with denominators cleared.

Proof of `prod_permutationInversions_mul`: by `prod_permutationInversions_permuted`, `G'_{σ'}`
is the product over the set `Bs` of ordered pairs `(i, j)` with `σ i < σ j` and
`(σ'σ) j < (σ'σ) i`. Both `i < j` and `i > j` occur. The pairs
of `Bs` with `i < j` are the inversions of `σ'σ` that are not inversions of `σ`. The pairs of
`Bs` with `i > j` are the reversed pairs `(j, i)` of the inversions `(i, j)` of `σ` that are not
inversions of `σ'σ`. Split `G_σ` and `G_{σ'σ}` along `inv σ ∩ inv (σ'σ)` and regroup.

## Pair products over lists

`listPairProduct f xs ys` is the product of `f x y` over all entries `x` of `xs` and `y` of
`ys`, taken with multiplicity. The module proves the swap, multiplicativity, congruence, map and
`flatMap` rules (`listPairProduct_swap`, `listPairProduct_mul`, `listPairProduct_congr`,
`listPairProduct_map`, `listPairProduct_flatMap`).

## Normalizing scalars of lists of real blocks

- `realListSwapScalar a xs ys z` is `listPairProduct (fun x y => swapScalar a x y z) xs ys`.
  Here `RealSwapRefinement.swapScalar a x y z` is
  `ε(z, x × y^∨, ψ_a) · L(z, x × y^∨)⁻¹ / L(1 + z, x × y^∨)⁻¹`, the ratio of the reciprocal
  pair `L`-factors (`realPairLFactor … .denominator`) times the pair `ε`-factor. For one entry
  in each list it is `swapScalar` itself (`realListSwapScalar_singleton`).
- `realPairLFactor_map_dual_denominator` and `realPairEpsilon_map_dual`: the reciprocal pair
  `L`-factor and the pair `ε`-factor of `xs` against the duals of `ys` are products over all
  pairs of entries (from `realPairLFactor_ofFn_denominator` and `realPairEpsilon_ofFn`).
- `realListSwapScalar_eq`: for one inverted pair of lists, the ratio of the normalizing factors
  is `realListSwapScalar`.
- `normalizingRatio_eq_prod`: for lists `ds` of real blocks,
  `normalizingDenominator PS σ ds a s / normalizingNumerator PS σ ds s` is the product of
  `realListSwapScalar a (ds i) (ds j) (s i - s j)` over `(i, j) ∈ inv σ`.
- `normalizationRatio_refinement_eq`: let `cs i` be lists of real characters with
  `(cs i).length = B.size i`. Refine `σ` to the coordinates
  (`singletonPermutation B σ`) and give the coordinates the characters
  `realRefinementCharacter cs hlen`. Then the normalizing ratio at `singletonParameter B s` is the
  product of `realListSwapScalar a ((cs i).map character) ((cs j).map character) (s i - s j)`
  over `(i, j) ∈ inv σ`. The proof uses `prod_singletonPermutation_inversions` and
  `ofFn_realRefinementCharacter`.

## Comparison at nonreal differences

Write `difference x y z = z + expOf x - expOf y` for the effective difference of two real blocks.

- `realBlockCharacters_exponent_im`: the ordered characters of a real block have the imaginary
  part of the block exponent.
- `realListSwapScalar_refine` (pair identity): suppose the weights of the induced entries of
  `xs` and `ys` are positive and `difference x y z` is nonreal for all entries `x ∈ xs`,
  `y ∈ ys`. Then refining both lists to their ordered characters does not change
  `realListSwapScalar a xs ys z · realListSwapScalar a ys xs (-z)`. After the list rules, this
  is the single-entry identity `RealSwapRefinement.swapScalar_refine`, applied entry by entry.
- `normalizingFactors_ne_zero_of_nonreal_lists`: if `difference x y (s i - s j)` is nonreal for
  all `(i, j) ∈ inv σ` and entries `x ∈ ds i`, `y ∈ ds j`, then both normalizing factors of
  `ds` are nonzero at `s`. Each reciprocal `L`-factor is a product over pairs of entries, and
  each factor is nonzero off the real line of the effective difference.
- `refinementNormalizingFactors_ne_zero`: under the same hypothesis on `dss`, both normalizing
  factors of the refinement to the ordered characters of `dss` are nonzero at
  `singletonParameter B s`. This follows from `normalizingFactors_ne_zero_of_nonreal` for single
  characters and `realBlockCharacters_exponent_im`, because a refined inversion lies over an
  inversion of `σ` (`mem_singletonPermutation_inversions_iff`).

## Sources

The normalizing factor `r(σ, π, s)` is that of C. Mœglin and J.-L. Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.1, printed p. 607. It is the product over
the inversions `(i, j)` of `σ` of
`L(s_i - s_j, π_i × π̃_j) / (L(1 + s_i - s_j, π_i × π̃_j) ε(s_i - s_j, π_i × π̃_j, ψ))`.
The ratio `normalizingDenominator / normalizingNumerator` in `normalizingRatio_eq_prod` is
`r(σ, π, s)⁻¹`. Accordingly `realListSwapScalar a (ds i) (ds j) (s_i - s_j)` is the inverse of
the factor of the inversion `(i, j)`, `ε`-factor included.

J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal. 84
(1989), Theorem 2.1, (R2), printed p. 28, states the parallel cocycle property for his
normalized operators. His normalizing factor is different: equation (3.2) of §3, printed
pp. 32–33, defines it as `L(0, π_λ, ρ̃) / L(1, π_λ, ρ̃)`, for the measure chosen there.

The comparison of the refined and unrefined scalars is internal to the Lean proof of the cocycle
relation in the module `Archimedean/RealLeviCocycle`. It is a computation with these factors,
reduced to the single-entry identity `RealSwapRefinement.swapScalar_refine` of the Library.
