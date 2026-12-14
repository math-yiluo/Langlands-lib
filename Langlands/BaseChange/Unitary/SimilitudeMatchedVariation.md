# Matched global tests by substitution

Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), pp. 291–295, compares traces while varying the distinguished test and holding the other places fixed. Here the two distinguished local groups are identified by `SimilitudeRealizationCharts` with the groups of a matrix datum.

For isolating tests, `varyBase` and `varyUpper` pull a matrix test back by the inverse of the corresponding group comparison and apply `SimilitudeTensorTest.vary`. If the matrix tests are the original components in those coordinates, `varyBase_self` and `varyUpper_self` recover the original adelic functions.

For a regularly matched pair, assume the local Haar measures at the prescribed place agree with the two normalized chart measures. `matched_variation` obtains refined tensor levels for the updated factors, using periodicity of the generator for the upper level. The refinement preserves all measures. At the prescribed place `SimilitudeRealizationCharts.localMatch` gives the missing comparison of sums. At every other place the original matching applies. The stabilizing place is distinct, so the elliptic cutoff is unchanged. The two infinite tests are also unchanged, which preserves their matching. The two global functions agree with the substitutions by `SimilitudeTensorTest.vary_eq`.

`trace_variation` applies `SimilitudeStableBaseChangeTraceComparison` as a hypothesis to these tensors. This gives the full trace identity on regularly matched tests and in particular on matched elementary tests. It does not assert that the original prescribed tests match or that the trace functionals have finite character expansions.
