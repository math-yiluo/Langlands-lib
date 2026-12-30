# Extending the lattice coordinates of a twisted height

Fix a `ChamberFrame` and an additive identification \(e\) of the image of
the twisted height with a full lattice \(\Lambda\) in a real vector space
\(E\). The map `realize` identifies \(E\) linearly with the Levi flat \(a\).
On the height of any rational Levi element \(m\), `realize_height` gives
the full projected local height of \(m\), including its central component.

To see this, take the image of the full projected height inside \(a\).
Reading the pairings with invariant characters identifies that image
additively with the twisted height image. Injectivity uses separation
and surjectivity uses the defining evaluation property. The span of the
pairing functionals has a finite generating subset of these functionals.
Evaluation on this subset still separates points, and on the image each
evaluation belongs to \((-\log q)\mathbb Z\), by the integer valuation
formula for the local height. The continuous injection into this finite
product of discrete groups proves discreteness. The spanning assumption
on the frame now makes the image a full lattice.

Choose a real basis whose integer span is \(\Lambda\). Transport its
integer basis along \(e^{-1}\) and the inverse of the pairing
identification. Mathlib's `Module.Basis.ofZLatticeBasis` turns this into
a real basis of \(a\). The corresponding real basis equivalence agrees
with the prescribed map on the entire lattice by integer linearity.
The kernel condition on the frame and `Weighted.leviHeightLinear_point`
therefore give `realize_relative` for every lattice vector.

The full projection is onto since its image contains a spanning set.
`relativeProject` subtracts the orthogonal projection onto the common
root kernel, which lies inside the Levi flat. The resulting map is onto
the relative space since that subtraction fixes every relative vector.
Both projections depend only on the invariant characters, by separation.
