# A descended atlas determines the original representation

`representableBy_of_descendedAtlas` takes a presheaf with its fppf sheaf
condition, representably closed diagonal and a surjective étale atlas.
Suppose the presheaf is represented after restriction along a flat,
surjective, quasi-compact base map. If the induced morphism from the
restricted atlas to the representing scheme is the pullback of a
morphism of schemes, its target represents the original presheaf.

Equality of two sections can be tested after a faithfully flat
quasi-compact scheme map. Their equalizer is represented by a closed
immersion. A lift to that closed subscheme descends along the effective
epimorphism because a closed immersion is a monomorphism. The descended
atlas morphism is étale and surjective by descent of scheme properties.
It and the original atlas have the same sectionwise kernel, since this
is true after the base change to the given representation. Reflection
uses the section separation just proved and faithfulness of faithfully
flat pullback on scheme morphisms. The common-kernel fppf quotient theorem
then identifies the presheaf with the functor of points of the target
scheme of the descended atlas.

The result combines `DiagonalEqualizer`, the effective-epimorphism and
local flat descent theorems for schemes, and `FppfQuotientRepresentability`.
