# Pulling discrete slices back to the product of block quotients

`HasDiscreteSliceRepresentative` is the discrete slice condition for a
function on a finite product. In each coordinate, for almost every reference
tuple, varying that coordinate gives a function equal almost everywhere to a
vector of the corresponding discrete part. This allows one to use an explicit
representative of an automorphic vector.

The internal lemma `ae_update_of_ae_pi` for sigma-finite factors splits off one
coordinate, swaps the factors and applies the almost everywhere implication of
Fubini's theorem. Hence an almost everywhere equality of functions gives
almost everywhere equal slices for almost every reference tuple. This gives
`HasDiscreteSliceRepresentative.toLp` for any square-integrable class
represented by the function.

Right translation on a quotient with invariant measure preserves the inner
product. Pullback by a measure-preserving map intertwines corresponding
translations when the map is equivariant, by composition of pullbacks in
$L^2$. For `KPTraceCoverData.hasBlockSliceModel_of_quotient`, assume the
ordered product is measure preserving for the specified measures as in
`KPTraceCoverData.exists_leviQuotientMeasure`. Restrict the resulting linear
isometry to the invariant subspace and use `leviQuotientProduct_translate` on
the power subgroups. A nonzero vector remains nonzero. If its representative
has discrete slices after composition with the product map, the first argument
above gives `HasDiscreteBlockSlices` for its image, completing the model.
