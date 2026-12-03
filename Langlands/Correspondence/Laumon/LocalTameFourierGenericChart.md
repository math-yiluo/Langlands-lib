# The blow-up chart over the arithmetic generic point

The chart used in Laumon (1987), proof of (2.5.3.1), sends `t` to the
coordinate `y = tt'` over the target trait. Over its arithmetic generic point
`η'`, the target uniformizer `t'` is a unit. The inverse chart map fixes `η'`
and pulls the source coordinate back to `y/t'`.

`tameInfinityGenericUniformizer` transports the nonzero uniformizer from the end
field to the ring of global sections of `η'`. The two inverse identities for
`tameInfinityBlowUpGenericIso` follow by comparing the structure morphisms and
computing on the affine coordinate. `puncturedDualInfinityToGm_appTop_coordinate`
uses the exponent `−1` at the dual infinity to identify the multiplicative
coordinate there with the inverse of that same unit.

Pulling back the section `tt'` by the inverse chart map gives `y`. The kernel
open and the punctured `y`-line therefore both pull back to the basic open of
`y` on the generic chart. The two pullback squares use the restrictions to
that basic open. There the restricted `tt'` and the restricted line
coordinate equal `y`, and the source Kummer parameter is the product of `y`
with the parameter pulled back from the arithmetic generic point.

[Laumon 1987, proof of (2.5.3.1), printed p. 166](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
