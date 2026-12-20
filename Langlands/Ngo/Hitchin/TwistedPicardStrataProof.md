# Picard strata for the twisted Chevalley bundle: proof

`Langlands.Ngo.Hitchin.twistedPicardStrata` proves
`Langlands.Ngo.Hitchin.TwistedPicardStrataStatement.{u, v, w, e}` for all
universes, with no hypotheses beyond those of the statement. The statement
specializes the description of the Picard component sheaves and of the
anisotropic open in Ngô Bảo Châu,
[*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), §§5.4.7–5.5, pp. 97–99, and the first
assertion of §6.1, p. 104, to the Chevalley bundle twisted by a line bundle
$D$ (see `TwistedPicardStrata.md`). The proof uses only `propext`,
`Classical.choice` and `Quot.sound`.

The proof contains no new geometry. It checks that the twisted cover, its Weyl
action and the universal outer frame satisfy the hypotheses of
`HitchinPicardStrataStatement` after base change to the geometric curve, and
then applies `hitchinPicardStrata`. The extra first two conclusions of the
twisted statement, invariance of the pulled back cover and deck compatibility
of the pulled back chart, come from the same base change.

## The twisted cover over the ground field

`toralTwistCover`, applied in good characteristic to the toral twist `U`,
shows that `U.cover` is finite, flat and surjective, and étale over
`U.regular`. The instances `twistedMap_finite`, `twistedMap_flat`,
`twistedMap_surjective` and `ToralTwist.Dilation.twistedCover_etale` of
`LineTwistProperty` carry these properties to `E.twistedCover D` and to its
restriction to `E.twistedRegular D`.

`toralTwistTorsor` shows that the Weyl group scheme `W` acts simply
transitively on regular lifts, and `twistedWeylTorsor` passes this to the
twisted cover: `SimplyTransitiveOver X₀ (E.twistedRegular D) (E.twistedCover D)
(W.twistedAction E D)`.

## Base change to the geometric curve

`torusChartBaseChange` is applied to the map `q` from the geometric curve, the
twisted cover, the action `W.twistedAction E D` and its invariance
`W.twistedAction_invariant E D`. It gives:

- finiteness, flatness and surjectivity of the pulled back cover, and
  étaleness over the inverse image of the regular open;
- simple transitivity of `Lie.pullAction q (W.twistedAction E D)` over that
  inverse image;
- invariance of the pulled back cover under this action;
- for the full chart `H₀`, the implication from `H₀.RespectsDeck` to
  `RespectsDeck` of `H₀.pullback q` with the deck sections pulled back along
  `q`.

The hypothesis on `H₀` therefore gives deck compatibility of the pulled back
chart. Together with the invariance this proves the first two conclusions of
the statement, and it supplies the premises of the hypothesis
`SplitPicardFormulas` on the geometric curve.

## The remaining hypotheses

- **Geometric connectedness of the full group.** The restriction of the twisted
  cover to the regular open is surjective, as the base change of a surjection
  along `isPullback_morphismRestrict`. The frame scheme `P₀` is surjective and
  the character lattice is free of finite rank, so
  `RegularTorusChart.geometricallyConnected` shows that the restriction of the
  full group to the regular open is geometrically connected.
- **The Weyl group scheme and the frame.** `W.finite` and `W.etale` give a
  finite étale group scheme; its base change along `q` is the second
  projection of a pullback, hence finite étale. The same holds for the pulled
  back frame scheme, which is also surjective.
- **Splitting.** `ToralTwist.Weyl.deckSections_isSplitting` shows that the deck
  sections of the universal frame split, and
  `DeckSections.IsSplitting.pullback` preserves this under base change along
  `q`.
- **Order of the Weyl group.** `weylOrderUnit` shows that the order of the Weyl
  group is a unit in the ground field. The ring map from the ground field to
  the algebraically closed field underlying `b` (`Spec.preimage b`) carries
  this unit to a unit of the geometric field.

## Application

`hitchinPicardStrata` is applied with the twisted Chevalley bundle as the
base, the pulled back twisted cover and action, the Weyl group, the outer
group `Θ` acting through `weylAction α`, the pulled back frame and deck
sections, the chart `H₀.pullback q`, the representation
`cameralRepresentation α` and the subgroups `cameralReflectionSubgroup α`.
The hypothesis of formulas on the geometric curve is specialized to the
invariance and deck compatibility proved above, and the rigidified
presentations are passed unchanged. The conclusion of `hitchinPicardStrata`
is the remainder of the twisted statement verbatim: the unique anisotropic
open over the ground field, the cartesian integral surjection of regular
bases, the epimorphism between the neutral and full component sheaves, the
universal cameral normalization, and on each pointed normalization the
marked models, monodromy labels, the descriptions by the two cocharacter
quotients and the selection of the vanishing-invariant strata.

The proof raises `maxHeartbeats` to 1600000 for the unification of the two
statements.
