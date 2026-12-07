# Conjugating the coordinates of `N_σ` by the compact block Levi

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviConjugationMeasure`.

Let `F` be `ℝ` or `ℂ` (`RCLike F`). The archimedean intertwining integral
(`IsIntertwiningIntegral` in `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`)
integrates `x ↦ f(w_σ⁻¹ n(x) g)` over the coordinates `x` of `N_σ = U_{σB} ∩ w_σ U⁻ w_σ⁻¹`,
each coordinate carrying an additive Haar measure `μ` of `F`. This module proves that for `y` in
the compact block Levi `K_M` of `B` (the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCurve` defines it as
`compactLevi F B`), and `m' = w_σ y w_σ⁻¹`,

`∫ φ(y w_σ⁻¹ n(x) h) dx = ∫ φ(w_σ⁻¹ n(x) m' h) dx`,

with the two integrands integrable together. Since `y w_σ⁻¹ n(x) = w_σ⁻¹ (m' n(x) m'⁻¹) m'`,
this is the statement that conjugation by `m'` preserves the measure on `N_σ`. This is the
classical fact that the modulus of the adjoint action of a compact group is trivial. The proof
below shows it directly: the conjugation is a linear map of the coordinates that preserves the
sum of the squared absolute values, so it maps a Euclidean ball onto itself and its determinant
has absolute value one.

## Main definitions

- `entrySqSum X = ∑_{p,q} ‖X_{pq}‖²`, the squared Frobenius norm.
- `rootMatrix τ x`: for a permutation `τ` of `Fin r` and coordinates `x` on the inversion roots
  `InversionRoot τ` (the pairs `p < q` with `τ⁻¹ q < τ⁻¹ p`), the matrix with entries `x` at the
  inversion roots and `0` elsewhere.
- `inversionConj τ g`: the `F`-linear map sending `x` to the entries of `g · rootMatrix τ x · g⁻¹`
  at the inversion roots.
- `NormalizesRoots τ g`: `g · rootMatrix τ x · g⁻¹` vanishes off the inversion roots for every `x`.
- `IsBlockDiagonal C m`: the entries of `m` across distinct blocks of the shape `C` vanish.

## Main results

General permutations `τ`:

- `entrySqSum_unitary_conj`: `entrySqSum (U X U*) = entrySqSum X` for unitary `U`. This is the
  trace identity `tr((U X U*)* (U X U*)) = tr(X* X)`.
- `inversionCoordinates_symm_val`: the element of `U ∩ τ U⁻ τ⁻¹` with coordinates `x` (the
  Library's `inversionCoordinates τ`) has matrix `1 + rootMatrix τ x`.
- `entrySqSum_rootMatrix`: `entrySqSum (rootMatrix τ x) = ∑_c ‖x_c‖²`.
- `inversionCoordinates_symm_inversionConj`: if `NormalizesRoots τ g`, then conjugating the element
  with coordinates `x` by `g` gives the element with coordinates `inversionConj τ g x`.
- `sum_sq_inversionConj`, `injective_inversionConj`: if `g` is moreover unitary, then
  `inversionConj τ g` preserves `∑_c ‖x_c‖²`, so it is injective.
- `measurePreserving_inversionConj`: under the same hypotheses `inversionConj τ g` preserves the
  product measure `Measure.pi (fun _ => μ)` for every additive Haar measure `μ` on `F`. Proof:
  the set `s = {x | ∑_c ‖x_c‖² ≤ 1}` is bounded and contains a ball around `0`, so its measure
  is positive and finite. The map is bijective (injective in finite dimension) and preserves the
  sum of squares, so it maps `s` onto `s`. Mathlib's `Measure.addHaar_image_linearMap` then gives
  `|det| = 1`, and `Measure.map_linearMap_addHaar_eq_smul_addHaar` gives the invariance.
- `integral_inversionConj`, `integrable_inversionConj_iff`: the change of variables
  `n ↦ g n g⁻¹` on `U ∩ τ U⁻ τ⁻¹` for integrals and integrability.

Block shapes, with `τ = B.blockPermutation σ⁻¹`:

- `isInversionRoot_iff_of_blockIndex_eq`: whether `(p, q)` is an inversion root of `τ` depends
  only on the blocks of `σB` containing `p` and `q`. This follows from the Library's
  `Unnormalized.isInversionRoot_index_iff`: the inversion roots are the positions in blocks
  `i < j` of `σB` with `σ⁻¹ j < σ⁻¹ i`.
- `normalizesRoots_of_isBlockDiagonal`: if `g` and `g⁻¹` are block diagonal for `σB`, then
  `NormalizesRoots τ g`. In a product `g X g⁻¹`, an entry `(p, q)` only involves the entries of
  `X` at positions in the same blocks as `p` and `q`.
- `isBlockDiagonal_leviEmbedding`, `leviEmbedding_mem_unitaryGroup`,
  `mem_unitaryGroup_of_mem_compactLevi`, `isBlockDiagonal_of_mem_compactLevi`,
  `normalizesRoots_of_mem_compactLevi`: the elements of the compact block Levi of `σB` are
  unitary and block diagonal, and so are their inverses. Hence they satisfy the hypotheses
  above. The conjugate transpose of a block diagonal matrix of unitary blocks is computed
  entrywise with the Library's `leviEmbedding_apply_same` and `leviEmbedding_apply_ne`.
- `titsLift_conj_apply`: conjugation by the archimedean Tits lift `t(τ)` moves the entry `(i, j)`
  to `(τ i, τ j)` and multiplies it by `(-1)^{d_i(τ)} (-1)^{d_j(τ)}`, with `d` the Library's
  `titsExponent`.
- `weylRepresentative_conj_leviEmbedding`: `w_σ · B.leviEmbedding F m · w_σ⁻¹` is the Levi
  embedding for `σB` of the family `i ↦ m (σ⁻¹ i)`. The signs cancel inside each block, because
  the Tits exponent is constant on the blocks of `B` (the Library's
  `titsExponent_blockPermutation_index_eq`). The proof follows the Library's proof of the p-adic
  version, `Langlands.NormalizedIntertwining.weylRepresentative_conj_leviEmbedding`.
- `weylRepresentative_conj_mem_compactLevi`: `w_σ K_M w_σ⁻¹` lies in the compact block Levi of
  `σB`.
- `integral_compactLevi_mul`, `integrable_compactLevi_mul_iff`: the displayed change of variables
  and the matching integrability statement. The integrals over the coordinates of `N_σ` are read
  on the inversion roots of `τ` (the module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics`,
  `integral_inversionRadical` and `integrable_inversionRadical_iff`), where
  `integral_inversionConj` applies to `m'`.
