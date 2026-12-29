# Restriction of the identity intervals

This is a compatibility argument for applying the global induction of
Arthur, *A stable trace formula III*, §1, (1.4)–(1.5), to the return
from an added finite place. Each identity interval compares the
ambient group and its proper Levis at two sets of places. The rank
bound retains both levels, but the proof of the stable tensor law must
also work with trace data confined to the retained groups.

## Tensor products

`Enlargement.TensorData` collects ordinary products, independence of
the extra orbital integrals and regular products in the quasisplit
case. `RawFamilies.tensorData` derives these from measured classes,
the tensor part law and the stated height and regular normalization
hypotheses. The proof uses independence on the raw source, then
`ordinaryProducts_of_tensorParts` and `regularProductsOfMeasures`.
The regular normalization hypothesis is on semisimple factors outside
the unramified classes.

`IdentityBasis.throughRank` carries over membership, the condition on
identity products and the transfer laws on unipotent parts. It
reconstructs the tensor law from `RegularProducts.stableTensor`.
The two regular normalizations come from the Hecke realization of the
restricted system, at the original and enlarged levels of the same
group. No trace above the bound is used.

## Restricting the interval

The proper Levi inequality gives `LeviData.rank_le`. Hence both
`LeviData` and the original radical measures restrict. The restricted
raw families give the very same series at corresponding levels.
`IdentityInterval.throughRank` therefore keeps the original enlarged
level, stable weights, integrals, central-character units, sections
and splitting. It applies the tensor argument on the ambient group
and separately on each proper Levi.

`RegularIntervals` assumes eventual existence of intervals equipped
with these product data at the archimedean set, conditional on the
integrality of the raw levels for the group and each Levi.
`RegularIntervals.throughRank` gives `ArchimedeanIntervals` on each
bounded system by restricting witnesses separately at each usable
place. The cofinite domain can depend on the identity case. This
construction takes no intersection over all cases or all ranks.
