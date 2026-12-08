# Small presentations of Harris's unitary data

`HarrisSmallUnitaryData` presents a totally real field, its quadratic CM extension,
and the central simple algebra with involution in universe zero. The presentation
records rational algebra equivalences to the original carriers. They commute with the
three structural algebra maps, and the algebra equivalence intertwines the involutions.

`HarrisSmallUnitaryData.ofFinite` reuses the construction in `harrisFormArithmetic`.
The fields and the algebra are finite-dimensional over ℚ, so they admit small copies
by `Module.Finite.small`. Transport the algebra maps to those copies. The commuting
maps preserve the quadratic degree and the dimension over the center. Conjugate the
involution by the algebra equivalence. The action on the center follows from
`cmConjugation_comm_of_ringEquiv`, and centrality and simplicity transfer by the ring
equivalences. `HarrisSmallUnitaryData.isDivision_iff` transfers the condition that
every nonzero element is a unit by applying the ring equivalence in both directions.
