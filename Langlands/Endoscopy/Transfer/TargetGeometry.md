# Stable neighborhoods and target geometry for ordinary lower data

`Langlands.Endoscopy.Transfer.Descent.TargetGeometryStatement` is an
internal reduction of the target condition of `SliceTransferStatement`.
It uses `Tempered.QuasiSplitRowsStatement` and `Tempered.SmallStableStatement`
as explicit premises. It is formulated for nonarchimedean local fields
of characteristic zero in `Type`, as in `Exponential.OrdinaryGroupData`.

## A domain for the entire stable class

For a matching problem with ordinary group data and any identity
neighborhood \(O\) in the target group \(Y.H(F)\), there exists a clopen
identity neighborhood \(W\) in the auxiliary group \(Y.J(F)\), invariant
under translation by the auxiliary kernel. Each point of \(W\) has a
rational conjugate whose projection lies in \(O\). For all matching
rows sufficiently close to the auxiliary identity, **every rational
point of the auxiliary geometric class** belongs to \(W\).

This follows by taking the inverse image of the target of a small
invariant exponential chart. The quasi-split row condition and the root
condition of the ordinary data yield regularity of the full Lie class
of the logarithm. The small stable class result in `StableChartStatement`
then puts the entire projected class in the chart.

## A semisimple chart

Let \(D\) be a descent chart with ordinary group data for one branch
\(i\). This requires a branch, and only its target is used to choose
the domain. Write \(q=D.q(p)\) for the lower auxiliary point. Assume
the base stabilizer scheme of the target slice is connected, or that
eventually `Slice.NoFusion` holds between the projection of \(q\) and
every lower group point.

Suppose \(B\) is a `TargetSlice` with `B.Algebraic`. Its lift \(L\)
has the form \(L(x)=j(x)L(1)\) for a group scheme homomorphism of
auxiliary groups intertwining the lower twist with the upper twisted
adjoint action at \(L(1)\). This algebraic condition ensures preservation
of geometric conjugacy. Two more comparisons are required along the
chart filter.

* Eventually, at each chosen lower stable representative, whenever
  its unshifted lift is regular, the two centralizer Haar measures
  pushed into the upper acting group agree.
* For some fixed \(b\in\mathbb C^\times\), eventually every upper
  central parameter \(c\) for which \(cL(q)\) is geometrically conjugate
  to \(p\) satisfies \(\chi_Y(c)^{-1}=b\,D.\mathrm{weight}(p)\).

Then `D.TargetGeometry` holds. The domain in this conclusion can
replace the original `B.W`. Take \(O\) inside the neighborhoods of
`TargetChartStatement` and `TargetRowStatement`, and use the first
part for the lower problem. Invariance of the row neighborhood permits
the use of projected rational conjugates. Central invariance of the
measure system gives the comparison at translated lifts. The result
leaves the construction of the algebraic lift and the two comparisons
as hypotheses. It does not address charts with fusion of lower classes.
