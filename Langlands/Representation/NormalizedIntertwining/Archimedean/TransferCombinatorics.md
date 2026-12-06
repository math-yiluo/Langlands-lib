# Refining a block shape to singletons: permutations, Weyl representatives and coordinates

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics`.

Let `F` be `ℝ` or `ℂ` (`RCLike F`), `B` a block shape of `N` with `m` blocks, and `σ` a
permutation of its blocks. The coordinate permutation `τ = B.blockPermutation σ⁻¹` of `Fin N`
moves position `a` of block `j` of `B` onto position `a` of block `σ j` of the permuted shape
`σB = permutedShape B σ`. Read as a permutation of the blocks of the singleton shape
`singletons N`, it is the refinement `singletonPermutation B σ` of `σ`. This module compares
the data that enter the archimedean intertwining integral (`IsIntertwiningIntegral` in
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`) for `(B, σ)` and for
`(singletons N, τ)`. They agree: the Weyl representative, the subgroup
`N_σ = U ∩ τ U⁻ τ⁻¹` with its product measure, and the cone of parameters, once parameters of
`B` are spread over the coordinates of their blocks. This is the bookkeeping for reducing
intertwining integrals of general blocks to those of principal series, where every block of
`B` is replaced by the characters of a principal series it is a quotient of.

## Main results

- `singletons_blockPermutation`: on the singleton shape, `blockPermutation e = e⁻¹`. This
  follows from the Library's `blockPermutation_index`, because the permuted singleton shape is
  definitionally the singleton shape and its numbering is the identity.
- `singletonPermutation B σ`: the permutation `B.blockPermutation σ⁻¹`, typed as a permutation of
  `Fin (singletons N).length`. With the previous item,
  `singletons_blockPermutation_singletonPermutation` says that its coordinate permutation is
  again `τ`.
- `weylRepresentative_singletonPermutation`: the Weyl representatives agree,
  `weylRepresentative F (singletons N) (singletonPermutation B σ) = weylRepresentative F B σ`.
  Both are the Tits lift of `τ`.
- `inversionRadical_eq_inversionCoordinates_symm`: the archimedean `inversionRadical F B σ`,
  composed with the Library's equivalence `Unnormalized.inversionCoordinatesEquiv B σ` from the
  inversion coordinates of `N_σ` to the inversion roots of `τ` (pairs `(p, q)` with `p < q` and
  `τ⁻¹ q < τ⁻¹ p`), is the element of `U ∩ τ U⁻ τ⁻¹` with the given entries at the inversion
  roots (`inversionCoordinates τ`). The proof compares matrix entries block by block, in the
  same way as the Library's non-archimedean `Unnormalized.inversionRadical_eq`.
- `measurePreserving_inversionCoordinatesEquiv`: relabelling coordinates along this equivalence
  (`MeasurableEquiv.piCongrLeft`) carries the product of copies of a σ-finite measure `μ` over
  the inversion coordinates to the product over the inversion roots
  (`measurePreserving_piCongrLeft`).
- `integrable_inversionRadical_iff`, `integral_inversionRadical`: for every
  `φ : GL_N(F) → E`, integrability and the integral of `x ↦ φ(inversionRadical F B σ x)` against
  the product measure are those of `X ↦ φ(n_τ(X))`, where `n_τ(X)` is the element of
  `U ∩ τ U⁻ τ⁻¹` with entries `X`. The right-hand sides depend only on `τ`.
- `integrable_inversionRadical_singletonPermutation_iff`,
  `integral_inversionRadical_singletonPermutation`: hence the intertwining integrands of `(B, σ)`
  and of `(singletons N, singletonPermutation B σ)` are integrable together and have the same
  integral, for every `φ`.
- `indexEquiv_symm_blockPermutation_inv`, `coordinateBlock_blockPermutation_inv`,
  `position_blockPermutation_inv`: `τ⁻¹` carries position `a` of block `i` of `σB` to position
  `a` of block `σ⁻¹ i` of `B`, in terms of the standard numberings `indexEquiv`. This is
  unfolding of the definition of `blockPermutation`.
- `singletonParameter B s`: the parameter `p ↦ s_{block of p}` of the singleton shape.
  `permutedParameter_singletonParameter`: permuting by the refined permutation and spreading
  over the coordinates commute: `permutedParameter (singletonPermutation B σ)
  (singletonParameter B s) = singletonParameter (σB) (permutedParameter σ s)`.
- `mem_permutationInversions_of_singletonPermutation`: if `p < q` and `τ q < τ p`, then the
  blocks `k`, `l` of `p`, `q` in `B` satisfy `k < l` and `σ l < σ k`. Positions in one block keep
  their order under `τ`, so `k ≠ l`; and `τ` keeps the order of blocks of `B` up to `σ`.
- `singletonParameter_cone`: consequently, if `c < Re(s_i - s_j)` for all inversions `(i, j)` of
  `σ`, then `c < Re(s̃_p - s̃_q)` for all inversions `(p, q)` of the refined permutation, where
  `s̃ = singletonParameter B s`. The cone of `σ` refines into the cone of the refined permutation.
