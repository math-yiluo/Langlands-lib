# Finite geometric torsors over coproducts of schemes

The module glues torsors under a group `G` over the summands of a coproduct of
schemes. Torsors are actions of `G` on objects of the small étale site,
satisfying the Library's predicate `IsFiniteGeometricTorsor`.

## Sums of morphisms

For a family `f c : X c ⟶ Y c`, `SigmaMapU4.isPullback_sigmaι_sigmaMap` in the `AnthropicFLT` port shows that each `f c` is the pullback of
`Limits.Sigma.map f : ∐ X ⟶ ∐ Y` along the inclusion of the summand `c`. The
instances `sigmaMap_isFinite`, `sigmaMap_etale` and `sigmaMap_surjective` say
that the sum of finite, étale or surjective morphisms is again finite, étale or
surjective, by `IsZariskiLocalAtTarget.sigmaMap`.

## Sums of torsors

For a family of actions `T c` of `G` on étale schemes over `S c`,
`sigmaTorsor T` is the action of `G` on `∐ c, (T c).V.left` over `∐ S`, with
structure map `sigmaTorsorHom T` (the sum of the structure maps) and deck
transformation `sigmaTorsorDeck T g` (the sum of the deck transformations of
`g`). `sigmaTorsor_isFiniteGeometricTorsor` shows that, for finite `G`, the sum
of finite geometric torsors is a finite geometric torsor. Finiteness and
surjectivity hold summandwise. For two separably-closed-field points of the
total space with the same image, `existsUnique_sigmaFactor` (from
`TorsorExtension`) places each point, and their common image, in a unique
summand; all three summands agree, the two points come from points of one
`T c` with the same image in `S c`, and the unique deck transformation there is
the required one (uniqueness by cancelling the summand inclusion, a
monomorphism).

## Gluing a comparison morphism

Let `X` be the coproduct of finitely many pieces `ιX c : Xc c ⟶ X` (given by a
colimit cofan `hX`), let `j : X ⟶ ∐ S` restrict on each piece to
`b c : Xc c ⟶ S c` followed by the summand inclusion (`hj`), let `P` be an
action of `G` on an étale scheme over `X`, and let
`e c : b c^* (T c) ≅ ιX c^* P` be isomorphisms of `G`-objects.

`nonempty_isColimit_pullbackCofan` shows that every scheme `Y` over `X` is the
coproduct of its restrictions `Y ×_X Xc c`: finite coproducts of schemes are
van Kampen colimits (Mathlib's `FinitaryExtensive.isVanKampen_finiteCoproducts`).
`sigmaComparisonPiece` is the morphism on the piece `c`: the inverse of `e c`
followed by the map from the pullback of `T c` along `b c` to the pullback of
`sigmaTorsor T` along `j`. `sigmaComparisonLeft` glues these pieces using the
coproduct description of `P`. It lies over `X` (`sigmaComparisonLeft_snd`) and
commutes with the deck transformations (`sigmaComparisonLeft_comm`); both are
checked on each piece, where they reduce to the compatibility of `e c` with
the action and the formulas of `etaleTorsorPullbackFunctor` for pulled-back
deck transformations. `sigmaComparison` is the resulting morphism of
`G`-objects

`P ⟶ (etaleTorsorPullbackFunctor j G).obj (sigmaTorsor T)`.

It is not shown here to be an isomorphism; the applications only need a
morphism of `G`-objects between torsors.

## Origin

This is derived, standard material on torsors over a disjoint union and on
gluing morphisms over a decomposition of a scheme into open and closed
pieces. It rests on Mathlib's extensivity of the category of schemes and on
the Library's coproduct results for morphism properties.
