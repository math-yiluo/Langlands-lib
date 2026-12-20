# Normalizing each rational class

`localOrbitStandard` proves `LocalOrbitStandardStatement`. Fix the
representatives in `LocalOrbit` and the ambient Haar measure from the
integral model. There is a unique compatible system of stabilizer and
left quotient measures in which each stabilizer's largest compact
subgroup has mass one.

The proof restricts the Lie sum data to one class at a time so that
each class can use its own torus. Each restriction has a singleton
class set and keeps the ambient measure, chosen point and quotient
measurable space. Taking the sole component of each standard system
gives a system on the original data, since the quotient integral
formula holds separately at each class. Conversely, any standard
system restricts to one on each singleton. Uniqueness there forces
equality of both measure fields `dt` and `ν` at every class. The
remaining fields of `LieSumData.Measures` are proofs.

For a representative \(t\), use the conjugator \(g\) from the
pinned presentation of \(y\). The product \(gt^{-1}\) takes the
endpoint of \(t\) to the same regular Cartan element as \(g\) takes
\(y\). The Weyl order condition in the local Levi data gives the
full toral centralizer by `weylUnitCentralizer`. Then
`toralConjugation` gives the Levi centralizer torus over the ground
field. The closed Levi inclusion and the containment in `LocalOrbit`
let `LocalOrbit.ambient_stabilizer` identify its rational points with
the ambient stabilizer by a topological group isomorphism.

The ambient rational points form a Hausdorff group. The model Haar
measure is regular and the modular character is trivial by reductivity,
so this measure is also right invariant. Thus the existence and
uniqueness clause of `compactLieMeasure` applies on each singleton.
Taking the identity as coordinates on that torus's own geometric
character lattice suffices.

For a `LocalLieFamily`, `toralOrbit_surjective` supplies a toral
representative of any regular parameter. The family's `represents`
field then gives the hypothesis of `localOrbitStandard`. Choosing the
unique system at each parameter defines `LocalLieFamily.standardize`.
The base points, orbit data and Lie sum data agree by definition.
Integrality is equivalent before and after the change since the
pinning and the scaling coefficients are unchanged. Pointwise
uniqueness gives equality of the measure fields for any already
standard family. Thus `standardize` fixes every standard family and,
in particular, applying it twice has the same effect as applying it once.
