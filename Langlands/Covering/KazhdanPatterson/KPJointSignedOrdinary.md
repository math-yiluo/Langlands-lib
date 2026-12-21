# Signed ordinary periods and discrete traces

`RankTwoMoments.HasOrdinaryPeriodExpansion` says that the truncation sets are
compact and that every ordinary presentation with trace-class discrete
compression admits the mixed-word spectral expansion on these sets. The
split Haar measure, truncation and quotient measure stay fixed as the finite
set, archimedean source, finite test, normalization and operator vary.
`exists_hasOrdinaryPeriodExpansion` takes the translated height cutoff of
`exists_ordinaryJointAsymptotic` and uses `isCompact_splitQuotientCutoff`.

For sources $a,b$ with a common finite test and normalization, the expansion
for $a+cb$ has discrete trace given by the operator $B_1+c B_2$. Indeed,
`discrete_word_traceClass` applies to each summand separately, so the trace
of the compressed word is additive and homogeneous. `ordinaryJointPeriod_combo`
proves the same identity on every cutoff using the compact support and
continuity supplied by the two presentations. Subtracting the second
asymptotic scaled by $-c$ combines the slopes and the spectral corrections.
This argument avoids factoring a sum of operators as a single product.

`HasOrdinaryPeriodExpansion.signed` uses `kpAmbientTest.presentation` for
the two correlations of a split pair. It assumes the joint finite matching,
Schwartz and unit conditions, compactness of the adele quotient and the
ordinary fixed-level trace-class statement. The latter gives the separate
trace-class bounds via `kpAmbientTest_discrete_traceClass`.
`signedJointSource_eq` identifies the resulting source with the one used
for the signed archimedean transfer. This proves the ordinary expansion
for all mixed words with the same finite normalization and cutoff.
