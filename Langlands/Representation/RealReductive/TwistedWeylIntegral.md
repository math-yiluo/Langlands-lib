# Change of variables on the regular part of a conjugation map

`integral_conjOrbit_on_open` applies the local measure comparison of
`IsExpLieAlgebra.exists_conjOrbitMap_pushforward` to the product of the quotient with an
open regular parameter set. When the fibres over its image all have size `d > 0`,
`map_restrict_eq_smul_of_locally` makes the pushforward of the absolute Jacobian times
the product measure equal to `d` times restricted Haar measure. Since the test function
vanishes off that image, integration of the pushforward computes `d` times its ambient
integral. Fubini and the compatible quotient measure formula replace the quotient orbital
integral by the whole-group orbital integral with the torus mass on the other side.

The same local comparison gives an embedding on a neighborhood of each point of a
regular fibre. Hence a compact regular fibre is finite. These are change-of-variables
steps for the Weyl formula in Waldspurger, arXiv:1205.1100v2, §4.1, printed pp. 102–103,
using the local conjugation theorem for exponential matrix Lie groups.
