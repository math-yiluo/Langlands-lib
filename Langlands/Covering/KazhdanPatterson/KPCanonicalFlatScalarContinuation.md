# Holomorphy of the regularized local scalar continuations

`KPCanonicalFlatScalarContinuationStatement` treats a fixed local
principal-series vector in the flat trivialization
`unramifiedSectionEquiv`. If each complex unit parameter varies
holomorphically on a complex normed space, the regularized scalar
continuation of that vector is holomorphic at each fixed group element.

The proof applies `KPRegularizedFamiliesExist` to choose a regularized
operator family. Its Laurent evaluation property gives a Laurent polynomial
for the fixed vector and evaluation point. The canonical scalar family agrees
with that evaluation by `kpCanonicalScalarFamily_scalarValue`.
Nonvanishing of each parameter makes every integer power holomorphic, and
the proof takes finite products and linear combinations to evaluate the
Laurent polynomial.

`kpRegularizedFamiliesExist` obtains the required regularized families from
`kpIntertwiningRationalityAtCover`, the form of Kazhdan and Patterson,
*Metaplectic forms*, Proposition I.2.3(b) and p. 66, for the supplied Haar
measure. `differentiable_kpFiniteHeightParameter` verifies the parameter
hypothesis for a finite-place height parameter by expressing it as the
exponential of a complex linear function.
