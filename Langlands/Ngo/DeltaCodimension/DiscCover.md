# The split cameral cover of a geometric disc

The local algebra used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.8, is obtained by pulling the split toral cover back along the arc of the
characteristic. This module identifies the two descriptions when the toral
cover is defined over a smaller field, as in the restriction of sections in
Proposition 5.7.2.

`ToralDisc.base_square` identifies the geometric toral quotient with the base change
of the quotient over the smaller field. This follows by applying `Spec` to
the tensor product comparison in `toralScalarExtension`. The same comparison
for toral space, followed by cancellation of the quotient square, gives
`cover_square`. For an arc over the larger field the defining tensor product
of `Local.cameralAlgebra` gives `disc_square`. Pasting these squares yields
`split_square`. Finally `split_equivariant` checks the action on functions
using `toralScalarMap_action`. A left action on the spectrum pulls back
functions by the inverse Weyl element.
