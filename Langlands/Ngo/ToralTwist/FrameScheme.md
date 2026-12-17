# The scheme of linear frames

An étale right torsor $\rho$ for a group $D$ and a representation
$R:D\to\mathrm{GL}_n(k)$ determine an auxiliary cover of the base $S$.
The construction in `GradeDescent.frames_exist` supplies the `Frames` data
used for descent in one degree. It works for arbitrary $S$ over $k$ and allows
$n=0$.

`matrices` and `columns` use the point descriptions of `GeneralLinear` and
`VectorGroup`, transported along the map–pullback adjunction. Restriction
on points applies the map on global functions entrywise. `scale` takes a
representation matrix to its value over a test, using the structural map to
$\operatorname{Spec} k$ and the global sections isomorphism for that spectrum.

`Matrices.translate` applies left multiplication by such a matrix to the
universal point. Naturality verifies this description for all points, and the
product law gives `Matrices.action`. The affine twist for this action is the
required frame scheme. In the chart of an outer frame $s$ a point has matrix
$A$, and in the chart of $sd$ its matrix is $R(d)^{-1}A$, with coefficients
extended to the test. `Frames.lift` takes the identity matrix in a given chart
and commutes with pullback.

The affine twist is affine over the base by `affineTwist`. Over each member
of an étale trivializing family the chart isomorphism identifies the twist
with the base change of the smooth general linear scheme. Smoothness follows
by fppf locality at the target. The lifts of the outer frames give points over
each member of that family and therefore prove surjectivity. These properties
make the scheme usable for faithfully flat descent of modules without a
finiteness assumption on the group of outer frame changes.
