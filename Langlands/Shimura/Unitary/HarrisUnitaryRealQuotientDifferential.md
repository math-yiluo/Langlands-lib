# Real right derivatives on the Harris norm-one quotients

The real exponential Lie model of the Harris norm-one matrix group is the
skew subspace for the signature involution. Differentiating the norm-one
identity along a matrix exponential gives the skew relation. Conversely the
involution sends the exponential of a skew matrix to its inverse, so the real
exponential curve lies in the group.

The smooth functions on the left quotient are defined using translates of
the identity exponential chart. Near each group element the proof extends a
function locally to the ambient matrix algebra by multiplying by the inverse
of that element, taking the local logarithm, projecting to the real model and
using the given smooth chart expression. The chain rule in this extension
represents a right derivative in direction \(Y\) by the linear vector field
\(u\mapsto uY\). The field sends smooth functions to smooth functions, and
the symmetry of the second derivative gives the matrix commutator formula.
`harrisUnitaryRealRightAction` is the resulting real infinitesimal action of the
right translations on the smooth quotient functions.

The description of the Lie model by skew matrices is `mem_harrisUnitaryLieModel_iff`. [The real Lie model](HarrisUnitaryLieModel.md)

The real-linear family `harrisUnitaryRealDerivativeLinear` bundles `harrisUnitarySmoothRealDerivative`. [The smooth Lie action](HarrisUnitarySmoothLieAction.md)
