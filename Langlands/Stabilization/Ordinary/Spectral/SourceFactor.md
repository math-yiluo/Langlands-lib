# Local data for a finite factor

For the minimal Levi case of Arthur, *A stable trace formula III. Proof
of the main theorems*, §5, Corollary 5.2 (pp. 71–73), the spectral
coordinates and even the local fields can vary with the place.
`SourceFactor` packages one nonarchimedean field of characteristic zero,
an ordinary source space, its central character and height data, a
translated unipotent basis and spectral tori. The unipotent labels
`induced`, parabolic spectral labels `P` and allowed labels `s` have
distinct roles. In particular the name `induced` designates the subset
used for the single-zero condition. The actual induction property is a
hypothesis of `single`.

`Test` is the space supported on `s`. `K` and `D` restrict the geometric
single-zero and double-zero submodules to that space. `sub` uses the
ambient inclusion. `par` consists of the individual parabolic components
at individual heights. `cut` projects to a free height with image in the
corresponding `window`. `levelUnit` uses the level-kernel criterion of
`sourceLevelUnit_mem` to put the centrally averaged normalized indicator
inside `Test`.

`Remainder U` asks for containment in `U` of the windows outside `P` at
all heights. `Remainder.cover` uses `SourceTori.partCover` on the allowed
labels. `single` applies `sourceRemainder_zero` with the proper regular
orbital approximation and inducedness hypotheses. `Expansion i` asks for
an orbital spectrum on one component at every free height. If all allowed
labels are parabolic, `Expansion.auxiliary` gives the remainder condition
for the double-zero submodule. `Expansion.restrict` transports the
spectrum through the equivalence forgetting the extra support condition.
This preserves the multiplier property by surjectivity.

`Stable` adds a choice of stable classes and a spectral detection
criterion on tests at fixed central character. `Stable.rows` are the
ordinary rational orbital evaluations at a specified height restricted
to `Test`. `Stable.fixed` applies the invariance of each row under its
height cut. `Stable.cover` uses `SourceTori.centralNullCover` to obtain
the second cover, for the joint kernel of the sums of these rows, from
the same remainder hypothesis. Global orbit products and the existence
of the local spectral expansions are separate inputs.
