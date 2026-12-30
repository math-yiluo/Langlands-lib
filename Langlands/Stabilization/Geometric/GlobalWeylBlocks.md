# Weyl blocks and original test comparisons

For the change of summation in Arthur, *On the transfer of distributions: weighted orbital integrals*, proof of Lemma 9.2, (9.14), pp. 91–94, and the rearrangement of *A stable trace formula I*, §10, pp. 139–140, both lists must carry compatible presentations of the stable labels. This module constructs the corresponding `Blocks` on the normalized global Weyl positions. It also gives a sufficient test for the original evaluations in `Blocks.Families`.

## Choice of blocks

For an original Weyl class, `reference` takes the base product position. Its product data and presentation are therefore already among those chosen on the product list. `Fibres.atProduct` uses the residual condition inherited from the old list. `Fibres.atFlag` supplies the distinguished block on the flag side. `Sources.presentations` reads the presentation from the direct test with original input zero. `flagTest_data` shows that the same presentation occurs for every matched test, including after identifying the original sets of places.

`Pullbacks` gives a common presented block for each comparison between a reference and a product or flag. `Pullbacks.blocks` uses the left change followed by the inverse right change. In the product case the two changes see the same subset in the common block, so `Common.respects` transports visibility back to the original lists. No visibility restriction is imposed on the flag change. The label type of the global Weyl family is `Unit`, as required for this selection.

## Tests at the original places

`Pullbacks.Tests` uses one family of original tests at each product position, including the reference itself. The presentation data must agree with the chosen product presentations. `Common.Null` asks that the right original test minus the left, after transport to the common presentation, be stably null. This condition is required for visible product indices and for flag indices that are visible or have nonzero stable integral. In the latter case an invisible index must also belong to the extra domain of the reference family.

`Tests.families` applies `Common.agree` to these two differences at exactly the matching indices of the constructed changes. The omitted product condition is stated outside the range of the enlarged original list. Equality of this range with the product range gives the required omission condition. The flag omission condition is used on the normalized flag range. `Tests.mem` gives membership in `familyTests`, and `span` extends a spanning set of such matched tests to the asserted span of `familyTests`. The existence of common pullbacks and the test hypotheses on a spanning set are inputs.
