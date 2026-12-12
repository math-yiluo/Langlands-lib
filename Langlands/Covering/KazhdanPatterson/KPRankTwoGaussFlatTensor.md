# Flat deformation of the Whittaker tensor

`gaussWhittakerFlatTorusSum` applies the Borel Iwasawa height at each place
to the restricted tensor factors before rational torus summation in the
rank-two calculation of Kazhdan and Patterson (*Metaplectic forms*, §II.3).
The local height is trivial on the coefficient group and the lifted
integral level, so the resulting tensor has the original genuine character
and is normalized at almost all places.

`gaussWhittakerFlatTorusSum_eq` identifies this construction with the Borel
flat deformation of the original rational torus sum. The adelic height
is the product of the local heights and is invariant under left
multiplication by a rational diagonal, by the product formula.

At a complex place, `gaussFlatLocalTensorFactor_complex` identifies the
deformed factor with the original split-cover construction at the shifted
principal-series parameter. In Iwasawa coordinates the local multiplier
is \(\prod_i (|a_i|^2)^{\nu_i}\), which gives the shift and preserves the
coefficient character.
