# Weight-compatible unitary charts

`exists_moyPrasadUnitaryChart` retains both weight-coordinate identities in the
construction of `exists_valuedUnitaryHeisenbergCoordinates`. It starts with the
algebraic unitary coordinates and the valuation formula at the coordinate origin.
The commutator pairing gives weight coordinates of weight $a$ on the vector
quotient, and the doubled root gives weight coordinates of weight $2a$ on the
center. In these coordinates the Heisenberg normal form yields a unitary chart
on rational points, which `unitaryChartUpgrade` realizes by a group-scheme
homomorphism. The valuation formula and the characterization of the center by
vanishing first coordinate equip this homomorphism with the valued-chart data.

The algebraic coordinates and valuation normalization come from Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §C.4.
