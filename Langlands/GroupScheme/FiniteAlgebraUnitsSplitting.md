# The unit group scheme over a matrix splitting field

Let \(A\) be a finite-dimensional central simple algebra over \(K\) and
let \(L\) be a field extension over which \(A\) becomes a matrix algebra.
For every test scheme over \(L\), use `baseChangePointsEquiv` to view
its points as units of \(A\) extended to the ring of global sections.
The extended matrix chart transports those units to invertible section
matrices. Naturality follows from `splittingMap_naturality`, and
`isoOfPointModels` gives the group-scheme isomorphism `splittingIso`.

The finite Galois splitting theorem supplies a field and a matrix
chart. The split general-linear group is connected reductive, and
reflection along the field extension proves connected reductivity of
the original unit group. The construction applies to the unit group
with any supplied finite basis.
