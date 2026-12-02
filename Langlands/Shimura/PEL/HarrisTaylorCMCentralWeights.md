# The differential and scalar weights of the Harris CM coefficients

`harrisSplitCentralWeightSpace` is the subspace on which the positive
scalar \((rI,r^2)\) acts by \(r^m\) for the integral weight \(m\).
Centrality makes the real group action preserve this subspace.
`HasHarrisCentralWeightDecomposition` asserts an internal direct sum
of these spaces, stability under the complexified Lie action, and
the infinitesimal scalar action \(m\) of the generator \((2,I)\) on
the weight-\(m\) space.

`CMHarrisCoefficientCentralWeightsStatement` asks for the complexified
differential of `cmHarrisRealCoefficientRep` and its indicated weight
decomposition for every complex embedding of the coefficient field.
The coefficient representation is algebraic on the actual real chart
through its functor of points. The algebraic scalar torus acts on its
finite-dimensional carrier through its Laurent characters. The
characters give the integral weights after restriction to the positive
real scalars. Differentiating the group action preserves the weight
spaces and differentiating \(r^m\) at \(1\) gives \(m\).
`IsHarrisDifferential.unitary` restricts the differential to the
norm-one group, where the multiplier along the included curve is
constant one.

Milne, *Algebraic Groups* (2017), Theorem 12.12, printed pp. 234–235,
gives the algebraic scalar weight decomposition. Knapp–Vogan,
*Cohomological Induction and Unitary Representations* (1995), (1.64)
and (1.86), give the Lie and compact compatibility used for
differentiated representations. Kottwitz, *On the \(\lambda\)-adic
representations associated to some simple Shimura varieties*, §1,
printed p. 655, uses the complexified algebraic coefficients in the
relative cohomology of the Harris similitude group.
