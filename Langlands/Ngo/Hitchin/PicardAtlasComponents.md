# Component equality for unframed Picard families

`Langlands.Ngo.Hitchin.PicardAtlasComponentsStatement` is a criterion for
the comparison of torsor families with the geometric component sheaf in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.3.5
(printed p. 59) and the opening of §5.5 (p. 98). Ngô uses smoothness of
the Picard stack over the base. This derived statement isolates the open
locus needed to compare arbitrary families with the sections described
by marked modifications.

Let `X` and `A` be schemes over `B`, `C` a scheme over `X`, and `a` a
parameter on the family of curves over `A` with values in `C`. Take a
smooth commutative group scheme `J` over `C`. Assume that its pullbacks
along the geometric parameters are affine over the corresponding curves.
The presheaf in the hypothesis assigns to each test over `A` the
isomorphism classes of torsors for the pulled-back group on the test
curve, before sheafification.

Assume this presheaf has a `FamilyAtlas` whose chart is smooth over `A`.
In particular the overlaps with test families have smooth surjective
covers satisfying the lifting condition of `FamilyOverlap`. Then on
each small étale test `U` over `A` and for each pair of assignments
induced by torsors there is one open of `U` detecting equality in
`picardComponents` for all geometric lifts to `U`. These components
identify isomorphic torsors and the two specializations of a family
over a connected scheme over the geometric field.

The criterion requires neither a choice of mark nor a representing scheme
for framed classes. Construction of the smooth atlas and the description
of the geometric component groups are separate from this statement.
