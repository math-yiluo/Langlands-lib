# Signed Weyl representatives of block permutations over `ℝ` and `ℂ`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.WeylGeometry`. The Weyl
representative `weylRepresentative F B σ` of the module `Basic` is the Tits lift
`titsLift F τ = permutation τ · titsSign τ` of the coordinate permutation
`τ = B.blockPermutation σ⁻¹`, with the diagonal sign matrix of the Library's `titsExponent`.

- `titsDiagonalEntry F τ i = (-1)^{titsExponent τ i}`; it squares to one and is self-adjoint.
- `titsLift_conj_entry`: conjugation by `titsLift τ` reindexes a matrix along `τ` and multiplies
  the entry `(i, j)` by the signs at `i` and `j`.
- `permutation_mem_unitaryCompact`, `titsSign_mem_unitaryCompact`,
  `titsLift_mem_unitaryCompact`, `weylRepresentative_mem_unitaryCompact`: these matrices lie in
  `K = unitaryCompact F n`.
- `weylRepresentative_reverse`: the representative of `σ⁻¹` for the shape `σB` is the Tits lift
  of `τ⁻¹`. `titsLift_symm_mul_val`: `titsLift τ⁻¹ · titsLift τ` is the diagonal matrix of the
  products of the signs. `reverseWeylProduct B σ = w_{σ⁻¹} w_σ` is therefore a diagonal sign
  matrix, `reverseWeylProduct_mul_self` (`t² = 1`) and `reverseWeylProduct_mem_unitaryCompact`.

- `permutedLevi B σ m = (i ↦ m_{σ⁻¹ i})` reads a Levi element of `B` in the permuted shape `σB`;
  it is multiplicative, surjective (`Equiv.piCongrLeft'`), and
  `weylRepresentative_conj_permutedLevi`: `w_σ ι_B(m) w_σ⁻¹ = ι_{σB}(permutedLevi B σ m)`, which is
  `weylRepresentative_conj_leviEmbedding` (module `LeviConjugationMeasure`).

The module follows the non-archimedean
`Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry`.
