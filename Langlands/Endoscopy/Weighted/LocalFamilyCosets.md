# Counting cosets in a local Lie family

Fix a local Lie family \(U\), a regular parameter \(b\), and a rational
class \(c\) over \(b\). The construction `LocalLieFamily.normalizedCosets`
gives the unit coset data for \(c\) under the hypothesis `U.Standard`.
The theorem `normalizedCosets_normalized` identifies their normalization
with the measures of the family. The argument below derives the closedness
needed in `OrbitCosets` from the toral representative in the definition of
the family.

## Descent from a torus

Suppose that after a field extension \(K/F\), a Lie element of \(M\)
becomes conjugate to the image of a Lie element of a torus split over
\(K\). For any matrix representation of \(M\), restrict to the torus and
extend scalars to \(K\). The differential there gives a geometrically
semisimple matrix by `Lie.isSemisimpleElement_of_isSplitTorus`.
Compatibility of the tangent matrix with scalar extension, restriction and
conjugation identifies this matrix with \(a=m b' m^{-1}\), where \(b'\)
is the original tangent matrix over \(K\).

The minimal polynomial of \(a\) is separable by `SeparableSlice.separable_minpoly`.
Evaluation commutes with conjugation, so the same polynomial kills \(b'\).
Thus \(b'\) too is geometrically semisimple. By naturality of the tangent
matrix and `SeparableSlice.minpoly_map`, its minimal polynomial comes from
the minimal polynomial over \(F\). Separability descends along the field
embedding, giving geometric semisimplicity over \(F\). Applying this to
every representation proves `GeometricLie.semisimple_of_toral`.

## Rational classes

Take \(K\) to be the separable closure of \(F\). Choose a toral lift of
\(b\) and use `U.represents` to obtain \(m\) carrying the reference Lie
element to the pinned torus. If \(t\) represents \(c\),
`GeometricLie.extend_endpoint` identifies the scalar extension of its Levi
endpoint with the translate of the reference element by \(t\). Hence
\(m t^{-1}\) carries that endpoint to the torus. The descent argument
applies in the Levi and semisimplicity is preserved by the map to the
ambient group. This proves `LocalLieFamily.semisimple_point`.

The rational orbit is now closed by `RationalLie.closed_orbit_semisimple_local`.
This last assertion holds before imposing `U.Standard`. With the standard
normalization, `standardCosets` and `standardCosets_normalized` apply to
this closed orbit and give the asserted counting data.
