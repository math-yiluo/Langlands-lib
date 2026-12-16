# Representing scalar twists by schemes

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), p. 56 and §4.2.3, pp. 57–58, uses the multiplicative group torsor
of an invertible sheaf to twist schemes with scalar action and the Chevalley
morphism. `scalarTwist δ D` constructs such a twist for any scheme `C` over
`Y` equipped with a dilation `δ` and any line bundle `D` on `Y`. The scheme
`twistedBundle δ D` comes with a representation of `lineTwistFunctor δ D`.
For an equivariant map, `twistedMap` applies the induced morphism on twists
to the two chosen models. In a frame this morphism is given by the original
map, as shown in `LineTwistChart`.

## Descent in coordinates

Let a sieve `S` cover `Z` for a subcanonical topology on the slice over `Y`.
Given a compatible family of twisted points on `S`, fix a test `a : W ⟶ Z`
and a frame on `W`. For each `f` in the pullback sieve along `a`, read the
point at `f ≫ a` in the frame restricted along `f`. Compatibility and
naturality give a matching family of maps to `C`. Since the representable
presheaf of `C` is a sheaf, this family glues uniquely to a map `W ⟶ C`,
called `TwistedPoint.glueCoord`.

After further restriction or change of frame the required coordinate
identities hold on the covering sieve. Uniqueness for the representable
presheaf gives the identities on the whole test. Thus the coordinates define
a twisted point. On a test already in `S`, evaluating at the identity recovers
the given coordinate. Any other amalgamation agrees in every frame by the
same uniqueness argument. This proves `lineTwist_isSheaf`, specializing to
`lineTwistSheaf` for the fppf topology.

## Construction over the base

The chosen trivializing open neighborhoods of `D` form `lineFrameCover D`.
On each open the pulled-back scheme `C` represents the restriction by
`lineTwistLocalRepresentation`. Applying
`LocalRepresentation.exists_representation_zariski` to the sheaf and these
local models gives a global representing scheme. `scalarTwist` chooses a
scheme and a representing isomorphism from this existence result.
