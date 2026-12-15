# A radial span criterion for selected constant terms

Fix a `TraceChamber` for a positive-rank Kazhdan–Patterson cover and a finite right invariant measure on the automorphic quotient. Let `f i` be a family of square-integrable functions satisfying `TraceSmooth`, with the degree allowed to vary. Write `R u` for right translation of functions by `u` and `M` for `TraceChamber.mainTerm`.

Choose a map `t` on the quotient taking its values in a compact subset of the cover. Consider the functions

$$x \longmapsto M(R(t(x)^{-1}y)f_i)(x)$$

for all indices and all fixed cover elements `y`. The translation in this expression is chosen separately at each `x`, and the constant term is taken with that translation held fixed. `KPChamberRadialSpanStatement` assumes that this family spans a finite-dimensional complex vector space. It concludes that there is a common continuous real majorant with integrable square and values at least one, up to a nonnegative scalar depending on the index, for the absolute values of the original selected constant terms.

The motivation is to remove the compact right factor of a chamber representative before considering the span in the remaining variables. The criterion assumes the resulting finite-dimensionality. The analytic estimate follows from the bounded chamber remainder applied to right translates, continuity of the standard constant term, and `FiniteRadialSpanStatement`.
