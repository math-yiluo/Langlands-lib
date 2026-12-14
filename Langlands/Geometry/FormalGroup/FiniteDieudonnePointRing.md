# Coordinate algebra of a finite Dieudonné module

`PointRing` represents the covector-valued points of `FiniteDieudonnePoints`
on test algebras in the universe of the ground field. The algebra has one
variable for each element of the module, subject to all polynomial relations
satisfied by the initial entries of all points. The resulting evaluations
`specialize` therefore separate elements. Coordinates generate the algebra
by construction.

The main issue in this presentation is whether the universal sequences are
full covectors. For an element $x$, take the sequence of coordinates indexed
by $V^i x$. By `uniform_tail` in `FiniteDieudonnePointTail`, one power of the
ideal of sufficiently late coordinates maps to zero under every evaluation.
Separation gives the same nilpotence in the coordinate algebra. This defines
`universalCovector`, whose specialization at each point is the covector
assigned to $x$ by that point.

The same separation argument, applied coordinatewise after using naturality
of full covector operations, proves Witt linearity and compatibility with
Frobenius and Verschiebung. The resulting `universalPoint` takes an algebra
map to a point by applying it to the entries. Evaluation is its inverse by
generation and the specialization formula. This proves `pointEquiv` and
explains the construction directly from the defining conditions on points.
