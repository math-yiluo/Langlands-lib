# Normalized smooth integrals for a classical wall grading

`RootSpectrum.pinnedAt` and `pinnedAfter` specify normalized integrals
before choosing any continuations. For a compact lift $a$ from the initial
pair, `pinnedAt` uses `B.rootVolume r a a`. For a following compact lift $b$,
`pinnedAfter` uses `B.rootVolume r (a.inverseLift.ratio b) b`. The scale $r$
is nonnegative and nonzero. Both scalars are products of `pinnedFactor` over
the crossed directions, with the second expressed in the transported
parameter. Their scalar domains are `D.multiplier.domain` for the respective
pairs of compact labels. This requires each crossed forward factor to be
analytic at its spectral coordinate. `pinnedScalar_mero` follows by
multiplying the meromorphic Arthur scalar by the entire correction.

Assume an irreducible unitary coefficient, Cartan-paired root bases, trace
axes, and `WallTests` for the spectrum, bases, scale and coefficient. The
last hypothesis asks for the two-sided line tests on adjacent chambers with
the prescribed root volumes. Then `pinnedAt_unit` gives the identity family
for the unit lift, since the crossing set is empty. For `pinnedAt_product`
let $a,b,w$ be compact lifts with $w=ba z$ on representatives, for $z$ in
the initial zero Levi. Assume the action of $z^{-1}$ is scalar, this scalar
is the return scalar, and the scales on the returns are self-dual. The
representative and action equations construct a `RightDefect`. The three
integrals match the measures and factors of `pinnedIntegralProduct` by
construction, so that theorem gives their `IntegralData.ProductLaw`.

`WallGrading.real_product` and `complex_product` compute the return scalar
from a classical parameter. They use the weight and reduced-root paths of
`ArchimedeanClassicalSpectrum` with their two realizations, a standard
starting Levi, a grading for the given compact labels, and presentations
of the weight representations with relatively compact image. In the real
case assume `ClassicalFold.Form`, take inverse lambda factors per reduced
root, and require the positive measure scale $m$ to satisfy $m^2=|t|$ for
the character parameter $t$. In the complex case assume trivial lattice
action, use unit constants, and require $m=\lVert t\rVert$. These are
separate from the root volume scale $r$. The two central calculations give
the value of `J.torus` at the split-centre element of the weight path.
The hypotheses on the representatives and on the action of $z^{-1}$ by
this value, the irreducible unitary coefficient, the Cartan pairing and the
wall tests remain necessary inputs to these theorems.

The product law gives existence of the three normalized meromorphic families
and equality of their values on smooth sections for **any** independent
choices of such families wherever all three are regular, transporting the
parameter for the second. `ProductLaw.imaginary` specializes this equality
to imaginary parameters. Each `SmoothIntegral` gives the integral formula
on the intersection of the operator regular set, the scalar domain and the
interior of the weight integrability set under the unitarity hypothesis.
When the direct lift is the unit, `ProductLaw.inverseLaw` applies with
`pinnedAt_unit`.
