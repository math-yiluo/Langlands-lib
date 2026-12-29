# Chamber partners and their heights

For an aligned centralizer and a `ChamberEmbedding`, the two chamber bijections of `FacetChamberEquiv` can be used simultaneously. This realizes the partner and height conditions of `LeadingChambers` in one field. Write $b$ for the ambient Levi flat, $f$ for the embedding, and $A$ for the padded centralizer Levi flat.

## Rational partners

At a regular point $x\in b$, a vanishing ambient root must be in the Levi list $S$ by `Inherited.inner_eq_zero_iff_of_isRegular`. Choose the preimage $y$ under $f$ with the same real cocharacter. Any root in the centralizer list $T$ vanishing there lies in $S\cap T$. Hence the positive roots at $y$ form a chamber on the smaller Levi flat. `partner_mem` identifies this chamber with `partnerRoots` of the original chamber. Applying the inverse centralizer dictionary gives `partner`. At this common cocharacter `Aligned.exists_chamber_map` gives the inclusion of rational parabolics, compatible with the map of Levis.

For the `CentralizerChambers` structure, apply `LabelsChambers.equiv` on the smaller side. The labels of the partner chamber are the labels positive at $x$, hence the intersection required by `centralizerFace`. The coordinates are `Inherited.coord` on the ambient side and its centralizer analogue followed by $f$ on the smaller side. The character restriction identity follows from `LeadingFan.coord_restrict` under invariance of the ambient metric.

## Heights on the embedded roots

`heights` evaluates the centralizer chamber heights on the preimage of a finite set of embedded roots and maps the result by $f$. The negative heights form a positive orthogonal set under the characteristic, rank, metric and position hypotheses for the centralizer. This follows from the positivity theorem `isPositiveOrthogonalSet_of_form_lt`, with `faceParabolicStatement` and `formLtAcrossWalls`, and the transport lemma `EmbeddedChambers.positive`.

`restricted` gives the restricted height as the projection onto $b$ of the height of the embedded partner. At a regular ambient point the positive embedded roots already form a chamber. Any chamber containing them is equal to it by `eq_of_subset_of_mem_parabolics`, which gives `HeightsUnder`.

For a direction in the closure of an ambient chamber, monotonicity of `partnerRoots` gives the corresponding closure condition in $A$. The negative embedded heights satisfy the supporting inequalities of `SupportsChambers.of_positive`. Pairing with the original direction is unchanged by projection onto $b$, so the inequalities pass to the negative restricted heights. `SupportsChambers.positive` concludes their positivity.
