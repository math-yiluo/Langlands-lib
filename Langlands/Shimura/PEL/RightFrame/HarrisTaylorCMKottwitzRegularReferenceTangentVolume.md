# Cayley normalization of a supplied reference Haar measure at \(p\)

`ReferenceCentralizerHaarWithMeasureStatement` assigns the Cayley-box tangent
normalization to a given Haar measure on an ordinary centralizer with separable
characteristic polynomials in the finite matrix charts. The resulting
`ReferenceCentralizerHaar` has the given measure.

The proof uses the commutativity of the regular commutant to deduce right
invariance from left invariance. It chooses a tangent basis, applies
`exists_measure_cayleyBox_base` to that basis and the given measure, and sets
the scale to the positive coefficient of the eventual small-box volume
formula.

`RegularReferenceTangentVolumeStatement` specializes this construction to the
\(p\)-factor of the finite Haar measure of a regular rational stable reference.
The continuous centralizer isomorphism sends the factor to a Haar measure on
the ordinary centralizer of the local diagonal point.
`rationalRegularityInCharts` supplies separability in the geometric charts,
which descends to the finite charts by injectivity of the place embeddings.

This is the measure-normalization step for comparing the regular orbital
factors in Kottwitz's count and trace formulas (*J. Amer. Math. Soc.* 5
(1992), (19.2)–(19.5), pp. 441–442). The Cayley-box construction implements
this step using the common tangent volume of `KottwitzRegularOrbitalHaar`.
