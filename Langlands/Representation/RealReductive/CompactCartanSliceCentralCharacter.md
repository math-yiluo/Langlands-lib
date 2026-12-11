# Central characters in compact Cartan slice coordinates

`cartanSliceVermaCentralCharacter` evaluates the Verma central scalar on the
complexified exponential chart at highest weight \(\nu-\rho_\Delta\). It sends
the ambient central element to the chart by `expChartEnvelopingEquiv`.
When \(\Delta\) is the positive system selected by the regular chamber element,
`highestWeightVermaCentralCharacter_cartanSlice` identifies this scalar with
the compact Cartan central character of parameter \(\nu\).

The proof transports the Lie algebra action of the nonzero highest-weight
witness from `CompactCartanCentralCharacter` to the chart. The ordered basis
spans the positive submodule by vectors whose root labels belong to \(\Delta\).
These vectors kill the witness. The Cartan eigenvalue is checked on tensors
\(1\otimes Y\) and extended complex linearly. The half sum of roots commutes
with restriction to the compact part because that inclusion is surjective.
The universal enveloping actions agree after transport since they agree on
Lie algebra generators. Applying `highestWeightVector_center` to the same
witness equates the scalars.
