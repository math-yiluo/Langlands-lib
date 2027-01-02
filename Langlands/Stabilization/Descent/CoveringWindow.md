# Algebraic realization and exponential windows

`CoveringWindowStatement` gives sufficient conditions for the hypothesis
`CoveringDecomposition.Algebraic` on the very coordinates of the
[first exponential comparison](CoveringExponential.md). It also identifies
the group product span with a concrete algebraic tensor product.

The source convention is Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VI.1.1, pp. 592–593. The finite set $V$
includes the infinite places in the application. The tensor is algebraic
also across distinct infinite places. The fixed units outside $V$ do not
appear as variables. VI.5.6, p. 699, uses exponential descent at the
unipotent support. VII.5.9, pp. 831–832, compares stable orbital integrals
near the identity by multiplying local comparisons. The sufficient
conditions below are a way to use common data for the test reduction and
the single-product formula.

## Test functions

`factors` gives the vector space of the compactly supported local group
tests of [CoveringDecomposition](CoveringDecomposition.md), with real
plot smoothness at infinity and local constancy at the finite places.
`GroupTensor P` takes their tensor product over $\mathbb C$. At a group
tuple $g$, `tensorEval P` evaluates a tensor against the product of the
point evaluations at the $g_a$. The first assertion is that this map is
injective with image exactly `products P`. No completion is used.

`Generated C` asks for local subspaces of these factors and a multilinear
product into the given raw test space whose values span it. On each
product `C.realize` must agree with pointwise multiplication of the
factors. The full spaces are permitted. This is a sufficient calibration
for the abstract `ordinary.Test` in a chart. It uses no conditions on the
stable class or the ordinary orbital quotient. The conclusion is range
inclusion because proper local subspaces are allowed.

## The same windows for both comparisons

For a nilpotent parameter $p$ and a window $W$, `Fits p W` requires the
specified regularity of the total map `W.exp` and a neighborhood $U$ of
zero in $\mathbb R$ with $p^{-1}(U)\subseteq W.\mathrm{domain}$. It
requires inclusion for all Lie points in this preimage. The condition
`Atlas.small` on regular rows alone supplies no such assertion. Only
inside its domain must `W.exp` give exponential pairs by `W.graph`.

For any `Chart U P`, the second assertion gives both the range inclusion
from `Generated` and `LocalExponential` from `Fits` at an individual
place. The third assertion uses the source chart of the given row and
`m.atlas.window` at each place, obtaining `Algebraic m.coordinates`.
It leaves generation with its evaluation law, regularity and the domain
inclusions explicit. Constructing the atlas and local parameters is also
outside this statement. No other covering data or measures are changed.
