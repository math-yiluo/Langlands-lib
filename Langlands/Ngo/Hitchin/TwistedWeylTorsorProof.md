# Simple transitivity on the twisted toral cover: proof

`Langlands.Ngo.Hitchin.twistedWeylTorsor` proves
`Langlands.Ngo.Hitchin.TwistedWeylTorsorStatement.{u, v, w, z}` for all
universes, with no hypotheses beyond those of the statement. The statement
isolates a step of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§5.3–5.4: simple transitivity of the outer Weyl group on regular lifts to the
toral cover passes to the cover twisted by a line bundle `D` (see
`TwistedWeylTorsor.md`). The proof uses only `propext`, `Classical.choice` and
`Quot.sound`.

The proof has two parts. A general descent lemma reduces existence and
uniqueness of a group section to tests that carry a frame of `D`. In a frame
the twisted objects are the untwisted ones, where `W.SimplyTransitive`
applies.

## Descent from framed tests

`FramedDescent.existsUnique_act` works over any scheme `Y` with a line bundle
`D`, a group scheme `H` over `Y`, an action `α` of `H` on `T` over `Y`, a test
scheme `Z` over `Y` and two morphisms `t t' : Z ⟶ T`. Suppose that for every
test `U` with a frame of `D` and every `f : U ⟶ Z` exactly one section
`g : U ⟶ H` satisfies `α.act g (f ≫ t) = f ≫ t'`. Then exactly one section
`g : Z ⟶ H` satisfies `α.act g t = t'`.

For a point `r` of `Z`, `FramedDescent.frameOpen D Z r` is the preimage in
`Z` of the chosen trivializing neighbourhood `D.trivializingOpen` of the image
of `r`. It contains `r` (`mem_frameOpen`), so these opens cover `Z`
(`isOpenCover_frameOpen`). `FramedDescent.frame D Z r` restricts
`localFrame D` to this open, regarded as the test `testOpen Z (frameOpen D Z r)`
over `Y`.

- **Uniqueness.** By `SchemeAction.naturality`, a solution on `Z` restricts to
  a solution on each framed open, so two solutions agree there. Morphisms over
  `Y` that agree on the members of an open cover are equal
  (`FramedDescent.hom_ext`, from Mathlib's `Scheme.Cover.hom_ext` for
  `Scheme.openCoverOfIsOpenCover`).
- **Existence.** Choose the solution `g r` on each framed open. On the fibre
  product of two of these opens both pullbacks of the chosen solutions solve
  the problem for the same morphism to `Z`, by `pullback.condition`. The frame
  restricted from the first open makes them equal. This is the compatibility
  needed by Mathlib's `Scheme.Cover.glueMorphisms`. The glued morphism lies over
  `Y` and restricts to `g r` on each open (`Scheme.Cover.ι_glueMorphisms`). Then
  `α.act g t` and `t'` agree on every open of the cover, so they are equal by
  `FramedDescent.hom_ext`.

No property of `Z` is used. Morphisms are compared on an open cover and not on
points, so the lemma holds for arbitrary test schemes, including nonreduced
ones.

## The twisted statement

Take the data of the statement, a test scheme `Z` over `X.left`, and lifts
`t t' : Z ⟶ E.twistedSpace D` with `t ≫ E.twistedCover D = t' ≫ E.twistedCover D`
such that `t ≫ E.twistedCover D` has image in `E.twistedRegular D`. The proof
applies `existsUnique_act` to the action `W.twistedAction E D`. Fix a test
`U`, a morphism `g : U ⟶ Z` and a frame `e` of `D` on `U`. Let `x` and `y` be
the coordinates of `g ≫ t` and `g ≫ t'` in the frame `e`, that is, their
images under the chart of `scalarTwist (Dilation.ofGm E.spaceAction) D`.

- `Dilation.Equivariant.map_chart`, applied to `E.cover_equivariant`, says
  that the coordinate of a point composed with `E.twistedCover D` is the
  coordinate of the point composed with `A.cover`. Hence
  `x ≫ A.cover = y ≫ A.cover`.
- `E.preimage_twistedRegular e` identifies the preimage of
  `E.twistedRegular D` under `g ≫ t ≫ E.twistedCover D` with the preimage of
  `A.regular` under the coordinate of this composite, which is `x ≫ A.cover`
  by the previous item. The first preimage is all of `U`, because the image of
  `t ≫ E.twistedCover D` lies in `E.twistedRegular D`.
- `W.SimplyTransitive` therefore gives exactly one section `w : U ⟶ W.group.X`
  with `W.action.act w x = y`.
- `W.twistedAction_chart` states that the coordinate of
  `(W.twistedAction E D).act w (g ≫ t)` in the frame `e` is
  `W.action.act w x`. The chart is a bijection, so `w` carries `g ≫ t` to
  `g ≫ t'` exactly when `W.action.act w x = y`.

Thus existence and uniqueness hold on every framed test, and
`existsUnique_act` gives `SimplyTransitiveOver X (E.twistedRegular D)
(E.twistedCover D) (W.twistedAction E D)`.
