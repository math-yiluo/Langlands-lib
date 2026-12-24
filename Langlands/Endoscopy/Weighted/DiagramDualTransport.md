# The Weil cochain in common root coordinates

This is the dual analogue of `DiagramInversionTransport` in the comparison
of Mœglin–Waldspurger I.6.3(13). For a placement with powers $n$ from
`DiagramPinnedArgument`, take a point $v$ on the common dual torus whose
image differs from the parameter point by the differential of $t$. For
each common positive root, `dualArguments` applies `WeilInversion.argument`
to its value on $v$, using the multipliability flag of the corresponding
row. No dependence on the scale or adjustment of the row is needed.

`dual_value` uses the cycle equation and the fact that the dual root kills
the differential to recover the root value from the norm $x$. This value
is $x^{-n}$ on the original copy and $x^n$ on the opposite copy. The
coroot map likewise takes the inverse on the original copy. Thus each
evaluated common factor maps to the evaluation of `weilCommon` at the
corresponding place. `map_weilCommon` reindexes by the selected roots
using the isolation property of the placement, which ensures that every
inverted place occurs exactly once.

`map_weil_product` now expresses the quotient of the specified asymmetric
signs times the external correction as the image of the common inversion
product times the boundary of `weilShift`. The sign convention and its
relation to the asymmetric part of the cochain on printed p. 30 are
described in `DiagramWeilProduct`.
