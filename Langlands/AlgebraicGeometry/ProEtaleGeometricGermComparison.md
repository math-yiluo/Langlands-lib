# The comparison of étale and pro-étale geometric germs

`geometricProEtalePoint` associates to a geometric point `t` of `X` with
algebraically closed field the point of the small pro-étale site whose fibre at
an object is the set of lifts of `t` to that object, with a universe lift for
the pro-étale category. Such lifts exist on some member of every pro-étale
covering: pulling the covering family back along the geometric point gives a
jointly surjective family over `Spec Ω`, where `Ω` is the algebraically closed
field of the point, so some member of the pulled-back family has a point. That
member is weakly étale over `Spec Ω` and nonempty, hence admits a section over
`Spec Ω`, and this section gives the required lift. The fibre category of
elements is cofiltered and essentially small. The construction is
adapted from the weil-conjectures module
`WeilConjectures.AlgebraicGeometry.ProEtale.Comparison.ProEtaleComparisonStalk`.
Restricting this point along the inclusion of the small étale site into the
pro-étale site gives, up to the universe lift, the étale geometric point
`pointSmallEtale t`.

`etaleToProEtaleGeometricStalkIso` identifies the étale stalk at `t` of a sheaf of
modules with the pro-étale stalk at `geometricProEtalePoint t` of its image under
`comparisonUpperStar`. It composes the universe-lift comparison of stalks, the
comparison of the stalk of a comap point with the stalk of the pulled back sheaf,
and the identification of the sheaf pullback along the site inclusion with
`comparisonUpperStar`, which holds because both are left adjoint to the same
restriction functor.

`etaleToProEtaleGeometricStalkIso_germ` describes the map on germs: the germ of
an étale section at a lift `w` is sent to the germ, at the same lift, of the
section obtained by applying the unit of the comparison adjunction. The proof
combines the germ formulas of the universe-lift and comap comparisons, the
naturality of germs, and the formula for the unit under the uniqueness of left
adjoints.
