# Harris test functions in the similitude realization

The module derives the comparison between `KottwitzReal.TestFunction` and
`RealReductive.TestFunction` from the realization `harrisSimilitude` and the
definitions in `HarrisKottwitzRealTests` and `SplitComponent`. The realization
places a real similitude in the units of \((\mathbb R\otimes_{\mathbb Q}A)\times
\mathbb R\), with its algebra element and multiplier as coordinates.

## Lie algebra and split component

The two ambient projections commute with the exponential.
`mem_similitudeReal_lieAlgebra_iff` differentiates the similitude equation on
the exponential curve at the identity to obtain \(x+\sigma(x)=t\,1\) for a
tangent pair \((x,t)\). Conversely, the equation makes \(x\) and \(\sigma(x)\)
commute, since their sum is scalar. Exponentiating gives the similitude
equation along the entire curve, which proves Lie algebra membership.

Suppose the real algebra has a central unit \(z\) with \(\sigma(z)=-z\).
A central Lie algebra element \((x,t)\) commutes with every pair \((y,0)\)
whose first coordinate is skew. For arbitrary \(y\), this applies to
\(y-\sigma(y)\) and \(z(y+\sigma(y))\). Cancelling \(z\), adding the two
commutation identities and dividing by two shows that \(x\) commutes with
all \(y\).

On such a central coordinate the twisted involution agrees with \(\sigma\).
The self-adjoint condition in `lieSplitComponent` gives \(\sigma(x)=x\), so
the Lie algebra equation gives \(x=(t/2)\,1\). Each pair \((a\,1,2a)\) is
self-adjoint and central. Its exponential is the scalar with value \(e^a\)
and multiplier \(e^{2a}\). Every positive scalar arises in this way by taking
its logarithm.

For `harrisSimilitude`, the involution acts on the CM centre by complex
conjugation. Subtracting the conjugate of an element moved by conjugation
gives a nonzero skew element. Its image in the real algebra is a central
unit, so `mem_harrisSimilitude_splitComponent` applies the calculation to
identify the split component with the positive real scalars.

## Transport of tests

The realization map is smooth because it factors through `rangeEquiv` and
the smooth inclusion of its image in the ambient algebra. The linear
coordinates used in `IsSmoothReal` are smooth functions of this realization,
so a local smooth extension in those coordinates gives smoothness for the
exponential charts.

The multiplier is a continuous homomorphism to \(\mathbb R^\times\), so its
square is \(1\) on `zeroGroup`. That subgroup is closed, and its inclusion
in `normOne` is a closed embedding. Restriction therefore gives compact
support on `zeroGroup` from compact support on `normOne`.

`harrisSimilitudeTestFunction` uses the original complex-valued function
with the central character restricted along the inclusion of the split
component in the centre. Equivariance follows from the Harris covariance
identity for positive real scalars.
