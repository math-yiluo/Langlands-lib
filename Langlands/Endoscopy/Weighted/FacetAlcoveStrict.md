# Strictness across a single separating wall

For regular positions \(c,y\) with a unique separating wall,
`Chart.Realizes.lattice_not_le_of_adjacent` proves that the depth-zero
Lie lattice at \(y\) contains a vector outside the depth-zero lattice at
\(c\). The hypotheses are realization by a normalized chart, a bound on
the rank of the character lattice and the corresponding good
characteristic condition.

The argument uses the definition of a wall in `FacetIwahoriHecke`. Choose
a point \(v\) where the segment crosses the wall and a point \(w\) on
the wall witnessing occurrence of its defining root. The points can be
different. Since the regular endpoints are separated by only this wall,
the segment from \(v\) to \(y\) meets no other wall, so \(v\) is incident
to the alcove of \(y\) by `Transport.inClosure_of_only_wall`.

Orient the root \(a\) so \(c(a)<v(a)<y(a)\), using
`Transport.Occurs.exists_opposite` in `FacetOppositeGrade` if necessary.
At \(w\), choose a grade element nonzero in coordinate \(a\).
`increasing_grade` discards its toral component and keeps exactly the
root components \(b\) for which
\[
                   w(b)=v(b)<y(b).
\]
The position equations make this condition invariant under the transport
permutations. The retained components have equal root depths at \(w\)
and \(v\), so the denominator and equivariance conditions for the grade
at \(v\) hold. The component at \(a\) survives.

Lift this element to a vector \(X\) in the lattice at \(v\) by
`Chart.Realizes.leading_range`. Its toral bounds are strict. On roots
increasing toward \(y\), the depth-zero bounds become strict as soon as
we move toward \(y\). On the other roots the leading coefficients vanish
and the bounds are already strict at \(v\). By continuity of each scalar
bound and finiteness of the roots, one small positive step works for
all of them. By `Transport.InClosure.towards` the new point lies in the
alcove of \(y\). Constancy of the strict depth-zero lattice on that
alcove (`FacetAlcoveLattice`) places \(X\) in the lattice at \(y\).
Membership at \(c\) would force the reduction of coordinate \(a\) at
\(v\) to vanish, a contradiction.

Finally `Chart.Realizes.alcoveFixer_not_le_of_adjacent` transfers the
result to pointwise alcove fixers by the directed relative index identity
`Chart.Realizes.alcoveFixer_relIndex` from `FacetAlcoveIndex`. In the
orientation used here the index of the intersection in the fixer at
\(y\) equals the index of the lattice intersection in the lattice at
\(y\). Containment would make both indices one. This proves
`AlcoveFixerSeparationStatement` as `alcoveFixerSeparation`.
