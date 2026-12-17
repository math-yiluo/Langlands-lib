# The regular orbit on an outer twist

In the split setting the regular locus is the orbit of the Kostant section.
This is the geometric description in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §1.2, p. 10, used for descent in the proof of Lemma 2.1.1,
pp. 29–30. `Langlands.Ngo.TwistedRegularOrbitStatement` formulates the
corresponding description on a twisted Lie scheme.

Take a split pinned group over a field satisfying `GoodCharacteristic`.
On an arbitrary scheme over that field suppose given a toral twist and a
pinned group twist for the same étale right torsor. A `ToralTwist.KostantPair`
provides the split characteristic map and Kostant section and their counterparts
in the twisted coordinates. For this pair `K`, the open `K.regular` is defined
as the interior of the image of the twisted orbit map
\((g,c)\mapsto\operatorname{Ad}(g)\epsilon(c)\).

The assertion gives equality of this open with the entire image and smooth
surjectivity of the orbit map onto it. On every test scheme with a frame,
pulling the open back by a Lie point in that frame gives the pullback of the
split regular open by the corresponding split point. This comparison relates
the image definition to the split locus defined using stabilizer dimension.
