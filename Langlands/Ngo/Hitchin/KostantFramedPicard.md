# Marked geometric fibres for the line-twisted centralizer

The motivation is the rigidification at a regular semisimple mark in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and Proposition
4.5.7 (pp. 62–63). The construction here is over an algebraically closed
field of parameters on a smooth proper geometrically connected curve. It
uses `UnframedPicardPremise` for smooth representability of unframed
classes under a bound on sections. It does not establish that premise or
representability over the whole marked open.

For smooth affine commutative coefficients, `rigidifiedOfSections` applies
that premise on the base-changed curve and uses `rigidified_of_unframed`.
The other inputs are injective evaluation at the mark on every test and
a natural embedding of the group of sections into a finite étale group.
`sectionBound_of_comparison` obtains this embedding from
`unframedPicardOfComparison` when a homomorphism out of the centralizer
is invertible on a nonempty open and the target has finite étale sections.

For any unframed and framed models with the section bound,
`framingProjection_of_sections` gives `HasFramingProjection`. The
forgetful homomorphism is affine and smooth of some relative dimension,
and there is an étale homomorphism from the marked group to its kernel.
This follows by applying `framingProjection` to the identity comparison,
since `SectionsEmbedInFiniteEtale.locallyConstant` gives local constancy
of the centralizer sections themselves.

For the Kostant pair with centralizer comparison, assume good characteristic,
a reduced root datum with finite free lattices, a compatible finite outer
action and a regular semisimple mark. `lineRigidifiedOfSections` uses
`lineMarked_injective` for the line-twisted regular centralizer, together
with its smoothness and affineness. `lineRigidifiedOfComparison` instead
takes a comparison invertible on the regular open and finite étale sections
of its target. The mark witnesses nonemptiness of this open. Each
construction returns a `RigidifiedRepresentation` of the framed torsors
for that centralizer.
