# Transporting the geometric inversion product to the common roots

For the geometric comparison of Mœglin–Waldspurger I.6.3(13), this module
transports the combined group, auxiliary and Lie inversion arguments of
`DiagramPinnedArgument` to the common root coordinates of a `Placement`.

A `PinnedArgument.Row` records multipliability, differential scale and
adjustment. Its scalar parameter is nonzero on units in characteristic
zero. At the two signs this uses positivity of the numerical data. Away
from the signs it uses nonvanishing of $z-z^{-1}$ and $z+1$ in the
multipliable case and of $z-1$ in the ordinary case. `Row.argument`
raises the parameter to the signed exponent. Applying the same exponent
again recovers the parameter, since it is $1$ or $-1$.

`product_selected` reindexes a product over inversions by selected positive
places with an inversion test. Every inversion belongs to the gauge and
has a retained index by isolation. The place map is injective. In
`Placement.map_product`, the positive root bijection carries the inversion
test to the common sign test. Compatibility of coroot evaluations gives
the equality of products when the common arguments raised to the
specified powers agree with the original ones.

`positive_value` recovers the oriented norm from the common root character
on the transported point. For adapted denominators and powers given by
`DiagramRootChart.powers`, `map_combined` now identifies the image of the
combined diagram product with the common inversion product. Its vector
of arguments depends on the transported point and the numerical rows.
