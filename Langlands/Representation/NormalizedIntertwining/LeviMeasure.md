# A normalized two-sided Haar measure on the ambient Levi

The standard Levi is a finite product of general linear groups, one for each
positive block size. The construction takes the product of the Borel Haar
measures on those factors and pushes it forward under the continuous
multiplicative equivalence to the ambient block diagonal Levi. Left Haar
and right invariance of the factors give the corresponding product
properties. The equivalence transfers left Haar and intertwines right
translations.

The intersection of the ambient Levi with the maximal compact is nonempty,
open and compact in the Levi. Compactness uses closedness of the ambient Levi.
The transported measure therefore gives this intersection positive finite
mass. Multiplication by the reciprocal of that mass gives
`normalizedLeviMeasure`, which has mass one on the intersection and retains
both invariance properties.

## Provenance

The factor measures and their right invariance are those of
`RankinSelberg.GeneralLinearUnimodularity`. The remaining construction uses
finite products and the block diagonal Levi equivalence.
