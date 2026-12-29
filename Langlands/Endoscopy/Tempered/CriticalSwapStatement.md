# The dual centre and outer group at a simple unitary site

`CriticalSwapStatement` isolates the matrix calculation used for the
unitary terms of Mok §7.4, pp. 201–204. It is a consequence of the
definitions in `Endoscopy.Data.Basic` and `Stabilization.Coefficient.Geometry`.

Let \(D\) be an endoscopic datum of a twisted matrix L-group. The
hypothesis `CriticalTrace.Swaps D` asks for a continuous multiplicative
equivalence from \(\mathrm{GL}_n(\mathbf C)^2\) onto the ambient dual and
an automorphism \(\theta\) of the first general linear group such that
conjugation by the element \(D.s\) acts in these coordinates as
\[
 (x,y)\longmapsto (\theta^{-1}(y),\theta(x)).
\]
The hypothesis concerns the element of the datum itself. An action
formula only for the ambient twist would leave its inner modification
to be checked.

Then the centre of the endoscopic dual lies in the centre of the
ambient dual, and `D.Out` is a subsingleton. These are statements about
the dual groups. The centre inclusion here precedes taking fixed points.
The reason is that the fixed subgroup of the displayed action is a
connected graph projecting isomorphically to each factor.
