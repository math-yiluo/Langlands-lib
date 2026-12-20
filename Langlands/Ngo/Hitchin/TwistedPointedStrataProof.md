# The greatest stratum of the twisted pointed Hitchin base

`Langlands.Ngo.Hitchin.twistedPointedStrata` proves
[`TwistedPointedStrataStatement`](TwistedPointedStrata.md). It specializes the
relative results on cameral covers to the line bundle twist of the Chevalley
map. The geometric description of the labels follows Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
§§5.2–5.4 (pp. 92–97) and Lemmas 5.6.1 and 5.6.4 (pp. 100–101).

## The cover and the normalization

Write $W$ for the Weyl group and $\Theta$ for the outer group. By
`toralTwistCover` the outer twist is finite, flat and surjective, and
étale over the regular open. The transfer results in `LineTwistProperty`
give these properties for `E.twistedCover D`. The group scheme `W.group`
is finite étale. Theorems `toralTwistTorsor` and `twistedWeylTorsor`
give simple transitivity of its action on regular lifts after the line
bundle twist.

Apply `cameralDeltaExtensionInvariant` to the universal evaluation and the
split cover with `deckCharacterAction α`. This proves field extension
invariance before choosing any mark. Over the generically regular open,
`cameralNormalizationRepresentability` gives the universal normalization
and the separated finite type projection bijective on geometric points
(Proposition 5.2.1 and the discussion preceding it).

## A mark and its strata

Fix a point of the curve and its lift to $P$. The theorem
`PointedTorsorProof.pointedTorsor` gives the finite étale surjective Weyl
torsor over the regular evaluation locus and the étale map to the
generically regular open. The frame on $P$ supplies a trivialization for
`toralSpacePresentation`. This gives a split presentation of the Cartan
bundle and surjectivity of the regular Chevalley open over the curve.
Together with the assumed split presentation of the Chevalley bundle and
$\deg D>2g$, these give smoothness and geometric irreducibility by
`pointedIrreducible` (Lemma 5.3.2).

For any universal normalization, `pointedStratification` gives the
existence of strata as in (5.3.3). Fix any radicial stratification of this
pointed projection. The universal property of the frame gives
`deckSections_isSplitting`, hence geometric freeness of the outer deck
action by `DeckSections.IsSplitting.deck_free`. The unit supplied by
`weylOrderUnit` suffices for both `pointedMonodromy` and
`deltaConstantOnStrataFreeDeck`. The first gives the unique labelling by
inertia and the stabilizer of the marked component in the normalized
split curve, including the specialization properties of §§5.4.2–6. The
second uses freeness to give constancy of the defect on each stratum
(Lemma 5.6.1) without requiring invertibility of $|\Theta|$.

## The greatest index

In the scheme of sections take the intersection of the generically
regular open with `smoothCameralOpen`. The scheme is locally Noetherian
by local finite type over the field. Theorem `smoothCameralNonempty`
provides a point in both opens. For any rational parameter classified
in this intersection, `smooth_cameral_of_mem` gives smoothness of its
cameral curve. By `evaluation_classify` and `genericallyRegular_pullback`,
the parameter itself is generically regular. Thus `cameralConnected`
applies with the given connected $P$ and its frame, yielding connectedness
of the split cameral curve.

The identities `twistedAction_chart` and `deckSections_coord` identify the
Weyl action in a line frame and the Weyl coordinates in the outer frame.
With these identifications and the preceding open, `pointedMaximal`
gives a greatest index $i$ with label
$$(\ker(W\rtimes\Theta\to\Theta),\ W\rtimes\Theta)$$
as in Lemma 5.4.8. Apply `pointedTopDefect` to **this same index** using
the smoothness conclusion on the intersection. It gives defect zero at
every scheme point of that stratum (Lemma 5.6.4).
