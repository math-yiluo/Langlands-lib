# Diagonal and atlas criteria for action quotients

For a pseudofunctor with groupoid fibres, `Stacks.HasAffineDiagonal`
means that the presheaf of comparisons between any two objects over
the same test scheme is represented by a scheme affine over that test.
Forgetting affineness gives `HasSchemeDiagonal`.

`QuotientAffineDiagonalStatement` asserts this property for the quotient
of a separated scheme by an affine group scheme. This is an internal
representability problem for the pair groupoid of `TorsorQuotient`.
Its origin is the local description after trivializing the two torsors.
An isomorphism between trivial torsors is specified by translation by a
group element. Compatibility with the maps cuts out an equalizer in the
group, closed by separatedness of the target. Affine descent motivates
the global assertion. The file states this assertion without requiring
flatness of the group.

`property_of_group` proves that properties stable under isomorphisms and
base change and descending along surjective flat quasi-compact morphisms
pass from an affine group to each of its torsors. The torsor is affine
over the test scheme by `FppfTorsor.affine`, hence quasi-compact over it.
After pullback along the torsor projection, the shear isomorphism identifies
the projection with a base change of the group projection. Descent gives
the result.

Assuming `QuotientChartStatement`, `chart_isPresentation` uses the
actual torsor representing each point fibre and its identity étale atlas.
The torsor projection is surjective by definition, and the preceding
lemma gives its structural property. The case of smoothness gives an
Artin stack for a smooth affine group acting on a separated scheme, and
étaleness gives a Deligne–Mumford stack for an étale affine group acting
on a separated scheme. Both deductions also assume `QuotientStackStatement`
for fppf descent and `QuotientAffineDiagonalStatement` for the diagonal.
