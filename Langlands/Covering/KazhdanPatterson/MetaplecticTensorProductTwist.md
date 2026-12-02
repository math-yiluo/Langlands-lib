# Twisting a metaplectic tensor product

A smooth character of the ambient cover trivial on the determinant-power
preimage restricts to a smooth character of the covered Levi trivial on the
covering coefficients. `coveredLeviDeterminantPowerTwist` applies this
character to genuine Levi representations.

Suppose a Levi representation realizes the metaplectic tensor product for an
ambient central character. `IsGenuineMetaplecticTensorProduct.determinantPowerTwist`
shows that its twist realizes the product for the central character multiplied
by the restriction of the twisting character to the ambient centre. A scalar
twist preserves irreducibility. The determinant-power condition on each block
implies that condition on the whole determinant, so the twisting character
acts trivially on the subgroup where the tensor intertwiner is defined. The
same underlying linear map remains a nonzero intertwiner. This implements the
change of compatible ambient central character in Kaplan, Lapid and Zou,
Remark 4.4 and (4.8). [Journal article](https://doi.org/10.1090/ert/659)
