# Wing charts in a fixed splitting

`Langlands.Endoscopy.ClassicalTits.Even.WingStatement` states a change of
coordinates for the pinned representatives of the even orthogonal group.
It allows both steps of a product to use the same splitting even if their
source flags have opposite wings.

Let \(r^2=d\) in the splitting field and write \(\sigma\) for `swapLast`,
the sign change of the last axis. Write \(R_r\) for the matrix reading
of `fullFrame` and \(n(a)\) for `matrix .even K a`. For every signed
permutation \(a\) and every rational full orthogonal element \(g\), the
first clause gives

\[
 R_r(g)=n(a) \quad\Longleftrightarrow\quad
 R_{-r}(g)=n(\sigma a\sigma).
\]

This is an equality criterion for the prescribed matrices, including
their signs. Its origin is the exchange of the middle two basis vectors
in `wingBasis` when \(r\) changes sign. The exchange preserves the
pinning and realizes the diagram action on the roots. The formula also
includes the determinant \(-1\) component.

When the last cut is \(m\), the second clause identifies the Levi before
and after erasing the wing, both in the connected matrix model and in
the full group. In the split case one may thus use the wing chart to
describe the last \(\mathrm{SO}_2\) as a width-one general linear block.
The corresponding connected equality in the isometry model is part of
`EvenOrthogonal.StandardFlagStatement`.

For source and target wings \(w,w'\), let \(u_w\) be the identity if
\(w\) maps to \(r\), and \(\sigma\) if it maps to \(-r\). In the last
clause the signed block map \(B\) corresponds to \(u_{w'} a u_w\), with
residual sign zero since the wing charts use all axes. If \(R_r(g)=n(a)\),
conjugation by \(g\) carries the source chart value at \(x\) to the target
chart value at `B.act` applied to \(x\). In particular the inverse
transpose on a flipped block uses the pinned convention of `TitsBlocks`.
There is no assumption that the source wing maps to \(r\).

This statement is derived from the splitting and representatives of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.7 and Appendix A.3,
using the wing charts of `Tempered.EvenLeviTopologyStatement` and the
signed action of `TitsEvenAction`.
