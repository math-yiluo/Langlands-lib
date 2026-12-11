# Iwasawa decomposition of the standard Levi subgroups of the similitude group

Let `C : SimilitudeModel S n` be a local model of a unitary similitude group and `P` a
standard Levi shape, with standard Levi subgroup `C.standardLevi P` (block diagonal in each
component for the block shape `P.blocks w`).

## Main results

* `SimilitudeModel.exists_mul_mem_B_of_mem_standardLevi`: for `l ∈ C.standardLevi P` there
  is `k` in the hyperspecial level `C.K` and in `C.standardLevi P` with `l k ∈ C.B`.
* `hasCompactCosetCover_standardLevi`, `compactSpace_leftQuotient_standardLevi`: the
  quotient of `C.standardLevi P` by the Borel subgroup of
  `C.standardLeviPrincipalSeriesBorel P` is compact, since the intersection of `C.K` with
  the closed subgroup `C.standardLevi P` is compact.

## Proof

By `exists_mul_mem_B` (module `SimilitudeIwasawa`) there is `k ∈ C.K` with `l k` upper
triangular. In each component `k = l⁻¹ (l k)` is block upper triangular for `P.blocks w`, so
it has a block diagonal part `k_L` (`GeneralLinear.BlockShape.leviPart`, module
`BlockLeviPart`); its entries are entries of `k` (`leviPart_apply`), so `k_L` is integral, and
so is its inverse, the block diagonal part of `k⁻¹`. Since `l` is block diagonal,
`l k_L` is the block diagonal part of `l k`, hence upper triangular. The blocks at the
component `w̄` are the reversed blocks at `w`, and reversing coordinates is compatible with
reversing the blocks (`coordinateBlock_reverse_rev`), so taking block diagonal parts
commutes with the inverse adjoint; with `scalarUnits_mul_entry` this shows that `k_L`
satisfies the similitude equation with the multiplier of `k`. Hence `k_L ∈ C.K ∩
C.standardLevi P`.
