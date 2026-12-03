# Nearby-cycle models on the tame infinity chart

The arithmetic generic model and the trait model in `LocalTameFourier` and `NearbyCycles`
use the same strict chart and the same maps from its geometric generic fibre and special
fibre. Their input maps from the geometric generic fibre agree after composition to the
arithmetic chart, by the pullback square defining the generic chart.
`tameInfinityGenericNearbyCyclesIso` follows by composition of derived pullbacks and by
applying derived direct image and special inverse image to the resulting isomorphism.

For the product in Laumon (2.5.3.1), the projection to the line over the constant field
factors through the arithmetic chart. The target Kummer factor on the geometric generic
fibre is pulled back from the spectrum of the separable closure of the arithmetic fraction
field. `derivedKummerLineGeometricPointIso` identifies the Kummer line there with the unit.
The tensor product and unit comparisons for derived inverse image and the right unit
isomorphism thus reduce the pullback to that of the constant family of `tameInfinityLineFactor`.
Applying the shared direct and inverse images gives `tameInfinityGenericProductNearbyCyclesIso`.

The product and the use of its geometric nearby cycles come from Laumon 1987,
(2.5.3.1)–(2.5.3.2), printed pp. 165–167.
