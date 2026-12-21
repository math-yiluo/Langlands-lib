# Comparing signed families across Weil presentations

`planeSpectrum x` reads the set of orthogonal plane half-weights from the
standard real class `x`. On a discrete presentation, `Discrete.read` identifies
its elements with the numbers `k i / 2` on orthogonal planes and
`Discrete.halves` shows that these are positive and distinct. Thus using a
set loses no multiplicity on this domain.

`Chamber.weight_eq` compares presentations, even on different shapes.
The nonzero range of each increasing chamber list is its plane spectrum
by the `plane` and `extra` fields of `Chamber`. If the nonzero ranges agree,
one range is contained in the other, since only zero can distinguish them.
For equally long lists, uniqueness of the increasing enumeration of a
finite set gives equality. This includes the case of the additional zero
in type D.

`Cartan.Frame.orderedLift` forms the genuine character in ordered coordinates
with one sign per coordinate. For chamber weights `orderedLift_eq` rewrites
it as `Frame.lift` by restricting the signs to the plane positions. Every
other position contributes exponent zero. Conversely one can extend plane
signs by positive signs on unused coordinates. In `family_iff_ordered` the
chamber comparison therefore reduces the existential quantifier over row
presentations to any one discrete presentation.

`Cartan.Frame.family_congr` compares two such families for the same real
group, Cartan, positive system and measure. It assumes equal orthogonal
dimensions, equal plane spectra, and equality of the Cartan characters
coordinate by coordinate in increasing order. The proof reindexes the
numerator and the rho shift by the increasing identification of the two
index sets. The symplectic rows need not agree. The result concerns the
classical factor in `Frame.Family` and makes no assertion of equality of
full parameters or packets.
