# Levi and datum coordinates for enlarged stable labels

This construction combines the individual parametrizations of
`UnipotentSourceParameters` across the Levi sum. Its origin is the
rearrangement of the two sums in James Arthur, *A stable trace formula I*,
§10, pp. 139–140, using the stable terms of §7, (7.3)–(7.4).

`atLeviEquiv` groups the full and proper terms by a single Levi index
with the full group at the top. `partAt` takes the chosen enlarged
identity part at that Levi. The sources supply the appropriate lower
families via `lowerAt`. Applying the source equivalence separately at
each Levi gives `parameters` and preserves the stable label. A residual
index corresponds exactly to the absence of a proper datum. Restricting
the equivalence gives `residualParameters`.

A `Position` consists of the Levi and the optional proper datum. Within
a position the stable label coordinate determines the entire parameter.
Indeed, after identifying the Levi, equality of the positions gives the
same datum and equality of the coordinates gives the same underlying
label. Parameter extensionality then recovers the factors. The coordinate
uses the setting and label before transfer.

`orders_at` and `weight_at` compute the two Weyl orders and the
coefficient of each occurrence from its position. The orders are the
Levi and ambient orders, equal for the full group. The weight is one for
the distinguished term and the corresponding proper transfer weight
otherwise. The proofs reduce by surjectivity of the equivalence to the
full and proper cases and their two types of source. These formulas use
the specified Weyl orders and transfer weights.
