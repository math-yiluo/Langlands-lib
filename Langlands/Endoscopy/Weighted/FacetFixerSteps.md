# Subdividing a segment of positions

The construction in this module is a way to compare the rational Lie lattices in
`FacetPullback` along a segment. It uses a grid \(e^{-1}\mathbb Z\) containing
the finite valuations of all coordinates. The positions themselves can have
arbitrary rational root values.

For a coordinate \(a\), write \(v_a\) for its `coordShift` at \(v\). This is
\(v(\alpha)\) on the root coordinate indexed by \(\alpha\) and zero on toral
coordinates. `NoCrossing R e v w` means that a strict inequality between two
numbers \(z+v_a\) and \(z'+v_b\) with \(z,z'\) on the grid holds weakly at \(w\).
This relation is symmetric by contraposition and permits ties at either end.

`NoCrossing.subdivide` gives equally spaced positions from \(v\) to \(w\)
with this relation between consecutive positions. Indeed, for any coordinate
pair, the difference of shifts along the segment has the form \(A+tB\).
For \(B\ne0\), it can hit a grid value \(m/e\) only at
\(t=m/(eB)-A/B\). Clear the denominators of \(1/(eB)\) and \(A/B\)
for all pairs using a common positive integer \(n\). A strict reversal
between parameters \(\ell/n\) and \((\ell+1)/n\) would give an integer
strictly between \(\ell\) and \(\ell+1\). A constant difference never
reverses. The equations defining `Position` are preserved along the line.

For one step and a depth \(d\) at \(w\), `NoCrossing.exists_cut` takes
\[
q_a=\lceil e(d-w_a)\rceil/e,\qquad s=\min_a(q_a+v_a).
\]
The toral index ensures that the minimum is over a nonempty finite set.
For a grid value \(z\), minimality gives
\(d\le z+w_a\Rightarrow s\le z+v_a\).
Comparing with a coordinate attaining the minimum and using `NoCrossing`
gives \(s<z+v_a\Rightarrow d\le z+w_a\).

`Chart.Coordinates.Gridded.detect` applies these bounds coordinate by
coordinate. The lattice at \((w,d)\) lies in the one at \((v,s)\).
Within the latter, the former is the inverse image of `t.allowed w d v s`.
The only possible failure of the stronger bound is at exact equality with
the old cut, where the leading coordinate detects it. Zero coordinates have
infinite valuation and satisfy both bounds.
