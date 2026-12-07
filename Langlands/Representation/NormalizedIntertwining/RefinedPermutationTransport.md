# Refining a permuted block list

The module `Langlands.Representation.NormalizedIntertwining.RefinedPermutationTransport`
compares two refined lists. Let `B` be a block shape with refinement `S`, and let `σ` be a
permutation of the blocks. Refining the blocks of `σπ` with the moved refinement
`permutedRefinement B S σ` gives the refined list of `π` moved by `τ_σ = refinedPermutation B S σ`.
The module states the heterogeneous equalities behind this identification. They let one
transport a normalized operator on one list to the other (`normalized_transport` in
`NormalizedTransport`). This is the comparison of refined lists in Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)* (1989), §I.11, p. 641.

## Statements

- `permutedFlatten_length`: refining `permutedShape B σ` gives as many blocks as refining `B`.
- `permutedFlatten_index_match`: the refined block at position `k` of the refined permuted
  list is the refined block of `B` that `τ_σ` moves to position `k`. It is the inner block
  `a` of the outer block `σ⁻¹ i`.
- `permutedFlatten_family_heq T δ`: the flattened family of the permuted list
  (`Parabolic.flattenedSmoothFamily` with blocks `δ ∘ σ⁻¹`) is heterogeneously equal to
  `permutedBlocks τ_σ` of the flattened family of `B`.
- `permutedFlatten_parameter_heq v s`: the refined parameter of `σs` with exponents `v ∘ σ⁻¹`
  is heterogeneously equal to `permutedParameter τ_σ` of the refined parameter of `s`.
- `refinedPermutation_permuted_heq ρ`: on the refined permuted list, the refined permutation
  of `ρ` is heterogeneously equal to `τ_{ρσ} τ_σ⁻¹`.

## Proofs

The block shapes `(permutedShape B σ).flatten (permutedRefinement B S σ)` and
`permutedShape (B.flatten S) τ_σ` are equal (`permutedShape_flatten` of the module
`RefinementWeyl`). The equalities of families and parameters compare entries at
matching positions by `permutedFlatten_index_match`. The proofs follow those of the private
lemmas of `RefinementTargetEquiv`. The equality of permutations compares values at every
position: by `refinedPermutation_apply_val`, both permutations send the inner block `a` of the
outer block `i` of the permuted list to the inner block `a` of the outer block `ρ i`.
