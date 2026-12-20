# From flat Jacquet evaluations to the block operator line

This module gives a sufficient analytic input for the nonarchimedean GL
comparison in AGIKMS v3, §§1.8 and 2.1–2.3. It applies `RationalEvaluation`
to the models in `BlockModels`. All compact restrictions use
$K=\mathrm{GL}_N(\mathcal O_F)$.

`Operators.lineOfJacquet` constructs `X.Line d` for the unnormalized
and normalized rational families of `X`. It assumes source continuation
in the sense of `JacquetCell.Continues` and analytic evaluations of the
permuted target functional on flat sections on the same set $S$. The
permuted target may have a different initial Jacquet convergence region.
No integral formula for that target is required here.

For the source, `compactRestriction_source_symm` shows that the inverse
source equivalence takes a flat section to a family with fixed compact
restriction. Conversely `flat_source_extend` takes ordinary compact
extensions through the source equivalence to flat sections. Applied to the
permuted blocks this lets the target functional act analytically on the
flat inputs of `regularEvaluation_of_flat`.

The actual lift has target value space the original block tensor. The
functional `reindexedTarget` is the pullback along the map induced by
`reindex`. In `reindexedTarget_atParameter` this map cancels the inverse
map in `atParameter`, leaving the ordinary rational family in the permuted
model. Accordingly `regularEvaluation_atParameter` gives meromorphy and
analyticity at regular points for the transported evaluation. For the
normalized operator the presentation is regular at zero. Analyticity
there implies continuity, as needed to specialize the comparison.
