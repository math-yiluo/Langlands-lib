# Descent of the toral cover along an outer twist

`Langlands.Ngo.toralTwistCover` proves `ToralTwistCoverStatement` by
étale descent from the split toral cover. The
geometric assertions come from Ngô Bảo Châu, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §1.3.3, p. 11. The
split cover is described in §1.1, p. 9, and the full root discriminant
and the étale locus in §1.10, especially Lemma 1.10.1, p. 20.

## Comparing the maps on a chart

Fix a frame of the right torsor over a scheme $T$ over $S$. By the
compatibility of the two charts with a twisted morphism, the inverse
chart isomorphisms give a commutative square between the morphisms
pulled back to $T$. This square is cartesian since its vertical arrows
are isomorphisms. `TwistedSpace.IsTwistOf.isPullback` pastes it to the
base change square for the original morphism.

`TwistedSpace.IsTwistOf.property` chooses an étale cover of $S$ carrying
frames and pulls it back to the twisted target. On each member the map
is a base change of the original split map, by pasting once more with
the base change square along the structure map of $S$. This transfers
any property stable under base change to the map on the chart.
`Langlands.GroupScheme.RelativeLevi.property_of_etaleCover` then descends
the property provided it is Zariski local on the target and descends
along surjective flat morphisms locally of finite presentation.

## Restricting to the regular open

To compare opens, `TwistedSpace.chartIso_inv_fst` regards the inverse
target chart as a point of the original target via the base change
adjunction. The test scheme is the twisted target pulled back to $T$.
Applying the chart to this point gives the projection to the twisted
target, since the inverse chart followed by the chart is the identity.
Thus `ToralTwist.regular_chart` identifies the two inverse images of the
regular opens on this test scheme.

The lemma `restrict_on_chart` pulls the common map on the chart back
to the inverse image of the twisted open. Equality of the inverse images
lets its target map to the split open by the universal property of an
open immersion. Cancelling the two cartesian squares defining restriction
shows that the resulting map is a pullback of each restricted map.
`TwistedSpace.IsTwistOf.property_restrict` uses this comparison on the
cover pulled back once more to the twisted open.

## Applying descent

For the root datum and base in the statement, `toralRegularTorsorGraph`
supplies finiteness of the Weyl group and étaleness of the
split regular cover. With this finiteness, `toralCoverFinite` gives
finiteness of the entire split cover. `toralCoverFlat` gives flatness
and surjectivity of this cover. Applying the two descent lemmas to
`ToralTwist.cover_chart` proves finiteness, flatness and surjectivity
on the whole twisted target and étaleness over `ToralTwist.regular`.
The proof uses no torsor structure on the twisted regular cover.
