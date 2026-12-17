# A normalized volume form on the compact nilradical

Let $S$ be the dimension of the compact part of the nilradical.
`compactNilBasis` chooses an ordered basis, and `compactNilTuple` views
it in the compact algebra. The lemma `compactNilTuple_eval` expresses a
vector-valued alternating $S$-form on any tuple from the compact nilradical
as a determinant times its value on this basis. It follows by multilinear
extension and the permutation identity on distinct basis vectors. Thus
acting on this tuple by a compact Levi element multiplies any such value
by the determinant of `compactNilAction`.

Under `HasRootGeometry`, the compact nilradical is the positive part for
the grading point. A real adjoint eigenbasis splits the compact algebra
into that part and the nonpositive part. The compact Levi fixes the grading
point and hence preserves both summands. `compactNilProjection` is the
resulting equivariant projection to the compact nilradical.

The alternating form `volume` takes the determinant of the projections in
the chosen basis. It has value one on `compactNilTuple`, vanishes when an
argument lies in the compact Levi algebra, and transforms by the determinant
of `compactNilAction`. This construction provides the compact determinant
factor for alternating cochains of the standard degree, including degree
zero.
