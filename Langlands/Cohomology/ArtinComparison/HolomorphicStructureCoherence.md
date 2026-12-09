# Oka coherence on complex points of smooth schemes

`isCoherent_complexHolomorphicStructure_of_smooth` proves that the
holomorphic structure sheaf on the complex points of a smooth complex
scheme is coherent as a module over itself. The analytic input is
`AnalyticSpace.isCoherent_sheafKn` applied over `ℂ`. Its generators are
vectors of analytic sections whose germs span the kernel of the matrix
map at every point of a neighbourhood. The affine proof uses induction
on the dimension and Weierstrass preparation and division.
[Hironaka's affine Oka theorem](https://github.com/resolutionorg/hironaka/blob/044d89c9455859446fc5e986667319f910e15f4b/Hironaka/AnalyticSpace/Oka/Main.lean)

For a finite row, the proof reindexes by `Fin` and takes a matrix with
one output. Every supplied generator satisfies the row relation at each
stalk, so it satisfies the relation as a section. For any relation on a
smaller open, the stalkwise span yields coefficients at each point.
The proof lifts the finitely many coefficients on a common neighbourhood
and shrinks it so all the coordinate equalities hold as section equalities.

The theorem `exists_pointChart` supplies a regular chart at each complex
point. On corresponding opens, composing by the inverse chart takes
holomorphic sections to analytic sections of `AnalyticSpace.sheafKn`.
Conversely, an analytic section on the model open extends by zero to a
function on the model space that agrees with the section near every point
of that open. Its pullback supplies a local holomorphic representative.
The two maps are inverse by the chart identities and commute with
restriction. The theorem `hasLocallyGeneratedRowRelations_of_charts`
transports the section relations to the scheme, and
`isCoherent_unit_of_hasLocallyGeneratedRowRelations` proves coherence of the
holomorphic unit module.
