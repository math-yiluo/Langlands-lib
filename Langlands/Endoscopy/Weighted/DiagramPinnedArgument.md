# Geometric inversion arguments on a descended diagram

This module applies `PinnedArgument` to the geometric cochain of the torus
term in Mœglin–Waldspurger I.6.3(13). It uses the shifted splitting in
`DiagramPinnedWord` and the auxiliary product in `DiagramFullProduct`.

`DiagramRootChart.powers` uses exponent $-1$ at multipliable roots and
$1$ at all other roots. In particular every exponent is odd.
`NormCharacters.pinned` uses the given unit at norm values $1,-1$ and
$z-z^{-1}$ elsewhere, then applies `adapted`. Its adjustment factor is $2$
in the squared case and $1$ otherwise. `pinned_adapted` proves the scalar
adaptation condition, and `pinned_signs` proves both sign equations if the
input units are anti-invariant at the symmetric rows.

At a place, `positiveNorm` inverts the norm on the opposite copy, where
`positiveData` negates the two denominators. `positive_adapted` transports
the adaptation condition along the embedding and through this reversal.
`fullData_val` uses `residual_opp` to identify division by the norm with
evaluation of the auxiliary argument on the opposite copy.

`combinedData` is the shifted group argument times the full auxiliary
argument divided by `lieData`, the prescribed Lie splitting argument in
norm coroot coordinates. `combinedData_val` computes its image in the
ambient field by `PinnedArgument.combine`. It depends only on
multipliability, the oriented norm, differential scale and adjustment.
`special_product` groups the two contributions of each multipliable
inversion. `combined_product` then multiplies the three arguments on the
same inversion set. Identifying the Lie pinning product with the product
of `lieData` is a separate condition on the pinning.
