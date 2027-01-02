# Source measures and rational components in semisimple descent

`Langlands.Endoscopy.Transfer.Descent.SourceGeometryStatement` is an
internal reduction of the measure condition in [slice restriction](SliceRestriction.md).
It uses [centralizer comparison](SliceCentralizer.md) over a nonarchimedean
local field \(F\) of characteristic zero.

## The component factor

Write \(p\) for the semisimple base point, \(I\) for its full twisted
centralizer on \(F\)-points and \(H=j(M(F))\) for the rational points of
its algebraic identity component. Here \(j\) is the inclusion before
translation. `Slice.classComponents` is the set
\[
   C_x=\{Hg:g\in I,\ g^{-1}j(x)g=j(x)\}\subset H\backslash G(F).
\]
Thus a coset is counted when it has **some** representative satisfying
the condition. Only components meeting \(I\) on rational points enter.
For \(x\) in a suitable open conjugation-invariant neighborhood of one,
the transporter comparison identifies the displayed representatives
with the full twisted centralizer of \(y=j(x)p\). If \(x\) and \(y\)
are strongly regular for their respective actions, then
\[
   \operatorname{index}_X(y)=\# C_x\,\operatorname{index}_M(x).
\]
Both indices use the [rational component convention](../SimultaneousTransfer/Centralizer.md).
If the algebraic centralizer of \(p\) is connected, \(I=H\) and
\(\# C_x=1\).

## Haar measures on the slice

Assume that the lower action is ordinary and that \(j\) pulls the
upper source character back to the lower one. The first conclusion
constructs `SliceCoordinates` with any prescribed multiplicity field
\(n\). Its outer measure uses the image of the given Haar measure of
\(M(F)\) on \(H\) and the quotient measure relative to the ambient Haar
measure. Both conclusions require this normalization of the coordinates,
even if there are no regular pairs to test. On the neighborhood above,
`OuterMeasures` for the neutral
stabilizers is equivalent to equality of their Haar measures pushed
to \(G(F)\), by inclusion upstairs and by \(j\) downstairs. This comparison
uses no component multiplier.

For a chart branch whose lower classes satisfy `SmallSource`, assume this
equality eventually for all chosen representatives. If the base
centralizer is connected take \(n=1\). More generally assume \(\#C_x=n\)
eventually for every representative on the branch. Then the coordinates
can be chosen with multiplicity \(n\) satisfying `Chart.SliceMeasures`.
This implication uses the same \(n\) for the whole branch. No constancy
of the count for an arbitrary disconnected centralizer is asserted.
