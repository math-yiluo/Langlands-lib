# Comparison cochains and the metaplectic tensor product

The realization of a metaplectic tensor product of fixed block representations
with a fixed ambient central character is independent of the comparison
cochain. `isGenuineMetaplecticTensorProduct_iff_of_comparison` uses the
same local splittings, coefficient character and covered Levi representation
on both sides. The power exponent is nonzero in the local field and
kills the coefficient group.

The cochain is used in the realization predicate only to construct the
source of the intertwiner. This source is the descended tensor of the smooth
block representations restricted to the determinant-power subgroups.
`coveredLeviPowerTensor_eq` identifies the two descended tensors, giving the
same nonzero-intertwiner condition. This is the cochain independence of the
construction using the determinant-power Levi in Kaplan, Lapid and Zou,
§4.2 and (4.8). [Journal article](https://doi.org/10.1090/ert/659)
