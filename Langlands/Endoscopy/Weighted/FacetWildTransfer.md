# Transferring equality of actions across a perturbation

`Wild.transfer` concerns two charts realizing one transport \(t\), with
coordinates on a common valuation grid of denominator \(e\). Let \(v,w\)
be positions for \(t\) satisfying `Wild.Near R e v w`. Take one element
of each group fixing both \(v\) and \(w\).
Suppose the elements match at \(w\) and preserve the groups of coordinates
with equal displacement at \(v\), in the sense of `Wild.Preserves`. The
same elements then match at every depth at \(v\).

Fix a depth \(d\) and an output coordinate \(a\), allowing the whole
toral summand as a coordinate. If the cut \(d-v_a\) is off the common
valuation grid, the bound on that coordinate is strict. The kernel
description of reduction makes both outputs zero there.

Otherwise put \(s=d+w_a-v_a\). The projection to the grade at \((w,s)\)
retains precisely the coordinates \(c\) with \(w_c-v_c=s-d\). In
particular it retains \(a\). Projecting back to \((v,d)\) gives a vector
in the allowed set of `FacetPullback`, with unchanged forward projection.

`Preserves.lift` applies this operation to the leading term of an input
and lifts the result to the rational lattice at \((v,d)\) by surjectivity
of reduction. By `Near.closure` and `Gridded.closureAt` the lift belongs
to the lattice at \((w,s)\) as well. Its transform belongs to both lattices
since the element fixes both positions. By `Preserves.congr` the projected
output agrees with that for the original input. The projection formula of
`Gridded.closureAt` thus identifies both projected leading terms with those
of this new pair at \((w,s)\).

For equal original leading terms the two lifts have equal leading terms
at \((w,s)\). Matching there gives equality of the projected outputs,
hence of coordinate \(a\). Only the lifts and the depth \(s\) depend on
this coordinate. The matching elements remain fixed throughout.
