# Local lifts from an elliptic torus image

Mœglin–Waldspurger, vol. 1, I.4.13 (2)–(6), pp. 101–102, describe
images on the elliptic tori by covariance and local smooth extension
after sign normalization. In I.5.2 (3), p. 123, they use the description
for a function concentrated near one semisimple point. The stable
comparison is I.5.5 (2), p. 130.

`ArchOrbital.EllipticTori.Realizes C` expresses the sufficiency direction
for a subspace $C$ of an orbital quotient. The data specify regular
torus points, their orbital indices, relations carrying unit factors,
an ambient space for compact support bounds and charts testing smooth
extension. The relations can encode transport by conjugation or a
central character. Smoothness is tested by `RealRoot.SmoothAlong` from
[RealCuspExtension](RealCuspExtension.md), including smoothness on a
neighborhood of the chart center.

An `EllipticPiece.Patch` gives each regular point $p$ a coordinate $v_p$
and a weight $a_p$. For a smooth equivariant function $f$ supported in
the chosen neighborhood $U$ of zero, `extend` sets
$\varphi(p)=a_p f(v_p)$. A zero weight implements extension by zero.
The patch supplies four geometric conditions.

* A compact set contains the ambient parameters where the weight is
  nonzero and the coordinate is in $U$.
* Transport of weighted coordinates respects the prescribed factors.
* In each sign-normalized chart the weighted coordinates agree locally
  on the regular set with smooth functions $m$ and $u$ of the chart
  variable, up to the compatibility relation below.
* Along each chamber ray either the desired weight and all evaluations
  on $C$ vanish, or an orbital row is given by a multiple of a torus
  row with compatible coordinates. This holds for small positive radii.

`Compatible` compares two weighted coordinates. Either both terms
vanish by their weights or the support bound, or their vectors are
related by a group element and their weights differ by the prescribed
character factor. In both cases the weighted values of $f$ agree.
Consequently the extension is covariant, and $m\cdot(f\circ u)$ is a
smooth representative after sign normalization. Apply `Realizes` to
obtain a test in $C$. Evaluating it on the rays proves `smoothLifts`,
the local input to [ChamberWeylCutoff](ChamberWeylCutoff.md).

For the real K-space source, `KDiagram.sourceTori` takes these data
from [RealCuspInversion](RealCuspInversion.md). `realizes_sourceTori`
applies the source clause of `Coordinates.Descent` directly. The module
assumes the relevant global image property and the patch data. It does
not prove geometric descent or the existence of the charts.
