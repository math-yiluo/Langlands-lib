# Generating the adelic covered Levi

For a positive ambient rank, `surjective_enlargedPowerProduct` proves that
the covered adelic Levi is the product of the image of `powerBlockProduct`
and its centralizer under `KPMezoAssumptionOne`. The homomorphism
`enlargedPowerProduct` uses the centralizer as the first factor.

A scalar lift in one block commutes with that block's determinant-power
subgroup by `blockScalar_commute_power`. It commutes with the other power
subgroups by `kpAdelicBlockCommutation`. Thus its image belongs to the
enlarged product by `blockCentralizerProduct.mem_of_commute`.

For each block of size $s$, `IsKPLeviPowerMap.coprime` gives $(n,s)=1$.
The Bézout identity underlying `blockScalarCorrection` writes a determinant
$d$ as $b^s a^n$. Choose a lift $z$ of the scalar $b$. For an element $g$
with determinant $d$, the element $z^{-1}g$ lies in the power subgroup by
`power_remainder` in `KPLeviScalarLevels`, used with the auxiliary idele $1$.
Both factors of $g$ now have image in the enlarged product.

Finally lift the linear coordinates of the given Levi element independently
using `surjective_coveredBlockProjection`. Their ordered product has the same
coordinates by `coveredLeviCoordinates_coveredBlock` and
`blockOrderedProduct_single`. The remaining discrepancy is a central
coefficient by `exists_coefficient_of_coveredLeviCoordinates_eq_one`. It also
belongs to the centralizer. This derives surjectivity without choosing a
multiplicative lifting of arbitrary linear blocks.
