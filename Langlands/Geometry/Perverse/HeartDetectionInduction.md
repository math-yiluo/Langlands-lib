# Induction by relative affine lines

`detectsHeartOfLineStep` derives `DetectsHeart` on every separated scheme of finite type over the finite field under the hypothesis `LineStep` of `HeartDetection`. This is an auxiliary reduction for the compact support weight criterion of Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), §5.2.

A tower of length zero is a finite scheme. Each new stage is any cartesian product of the preceding scheme with the affine line over the field. The iterated affine line over the ground field has such a presentation by base change of affine space.

`towerBaseChange` shows that scalar extension by any finite scheme preserves the length of a tower. At a successor stage, form the pullback of the preceding base with the extension. The universal property gives a projection to that pullback from the given extension of the top scheme. Cancellation of the bottom square and pasting with the relative line square give the new line square.

Induction now applies `detectsHeartFinite` in length zero. At a successor stage it supplies the hypotheses of `LineStep` on the preceding base and all its finite field extensions. Finally, `closedIntoTower` embeds any affine chart in a tower. The closed embedding and affine open reductions of `HeartDetection` give the conclusion.
