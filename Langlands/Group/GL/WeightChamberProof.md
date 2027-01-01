# The two separating scales for integral weights

`Langlands.GeneralLinear.BlockShape.weightChamber` proves
`Langlands.GeneralLinear.BlockShape.WeightChamberStatement` from
`Langlands.GeneralLinear.BlockShape.powerChamber`.

Write \(r=\|\pi\|\). Since \(0<r<1\), \(r^z\) is strictly decreasing in
the integer \(z\). The zero band includes norm one. Taking reciprocals
exchanges the two bounds and reverses the weight, including the conditions
for omitting an endpoint bound. If \(j<i\), then \(2j+1\le 2i-1\),
so the lower bound for \(j\) is at least the upper bound for \(i\).
The bounds are strict and a single entry cannot satisfy both.

The powers of \(\pi^z t\) tend to zero exactly when \(\|t\|<r^{-z}\).
For the inverse test the inequality reverses. Given blocks \(i<j\),
the scale attached to \(i\) supplies the upper bound at \(w_i\)
and the scale attached to \(j\) supplies the lower bound at \(w_j\).
The other two inequalities follow by monotonicity, since
\(2w_j+1\le 2w_i-1\). Existence of a later or earlier block whenever
the corresponding bound is required proves that the conjunction of the
two `PowerBand` predicates is exactly `NormBand` at each block weight.

Apply `powerChamber` at both scales to get Levi stability, transporter
containment, contraction and the diagonal criterion. For an intertwiner,
both tests hold on each nonzero entry. A nonzero term of its determinant
then supplies a single permutation satisfying the two tests simultaneously.
