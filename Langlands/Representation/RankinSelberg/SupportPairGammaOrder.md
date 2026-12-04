# Gamma orders at zero from supercuspidal supports over an identified field

Let `α : K ≃ J` be an isomorphism of p-adic fields. Let `π` and `σ` be
representations of `GL_{r+1}(J)` and `GL_{t+1}(J)` whose pullbacks along `α`
are equivalent to smooth representations of `GL(K)` with supercuspidal
supports `sπ` and `sσ`, multisets of rank-tagged supercuspidal classes over
`K` that are all unitarizable. The theorem `supportPairGammaOrder_fieldEquiv`
states that the order at `s = 0` of the spectral function of the symmetric
Rankin–Selberg gamma factor of `(π, σ)` is the number of pairs
`(x, y) ∈ sπ × sσ` with `x = y^∨`, counted with multiplicity.

This is the order formula of `unitarySupportPairGammaOrder` (module
`UnitarySupportPairGammaOrder`), read through supercuspidal supports over
`K`.

## Proof

`exists_irreducibleComponent_of_fieldEquiv_support` (module
`SupportFieldTransport`) presents `π` and `σ` as irreducible components of
normalized products of supercuspidal representations `A_i`, `B_j` over `J`.
The pullbacks of these representations along `α` enumerate `sπ` and `sσ`.
Unitarizability passes from the pullbacks to the `A_i` and `B_j` by
`SupercuspidalClass.isUnitarizable_fieldPullback_iff`.
`unitarySupportPairGammaOrder` then gives the order as the number of index
pairs `(i, j)` with `A_i` contragredient to `B_j`. By
`isRankContragredient_iff_fieldPullback_eq_dual` this is the number of index
pairs whose classes satisfy `a i = (b j)^∨`. The helper `sum_map_count_ofFn`
identifies the number of equal index pairs of two enumerations with the
pair count of the two multisets. It is applied to `sπ` and to the multiset
of duals of `sσ`.
