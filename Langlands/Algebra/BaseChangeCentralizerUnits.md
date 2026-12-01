# Scalar-extended centralizers of units

A unit commutes with a given unit exactly when the same equation holds for
its underlying ring element. Its inverse then commutes as well. The units
of the element centralizer algebra therefore form the group centralizer in
the full unit group. `elementCentralizerUnits` uses the equivalence between
the units of a submonoid and the subgroup of ambient units with both values
in the submonoid.

Under flat scalar extension, `baseChangeElementCentralizer` identifies the
extended algebra centralizer with the centralizer of the extended element.
Passing to units gives `baseChangeElementCentralizerUnits`. The resulting
map on underlying units is the tensor extension of the original inclusion
of the centralizer algebra.
