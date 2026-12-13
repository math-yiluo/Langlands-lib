# An invariant pairing on the similitude Lie algebra

For a finite-dimensional semisimple algebra in characteristic zero, the proof
adds the left-regular trace form to its pullback by the algebra involution.
If \(x\ne 0\), choose \(y\) with \(xyx=x\). The two terms of the form on \(x,y\)
are the traces of left multiplication by \(xy\) and its involution. Both are
nonzero idempotents, so their traces are positive integer ranks and their sum
is nonzero in the coefficient field.

The trace is taken over the base field. The similitude Lie algebra may take
its scalar values in a larger coefficient field. The involution preserves
the sum form and fixes these scalars. If a vector in the radical has
nonzero scalar part, pairing it with the inverse scalar gives a
contradiction since the trace of the identity is nonzero. Pairing the
resulting skew vector with \(y-\sigma(y)\) then shows it is orthogonal to
every ambient vector. Conjugacy invariance of linear trace gives invariance
under base-field algebra automorphisms commuting with the involution.

This is an algebraic consequence of the trace form and the rank formula for
idempotents in `TraceFormPairing`. The restriction uses the linear equations
in `SimilitudeLieAlgebra`.
