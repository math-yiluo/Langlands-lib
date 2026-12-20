# Normalized word convolutions on the covering quotient

`KPTraceCoverData.JointCoverPresentation` records a family of kernels \(k_l\),
a common constant \(z\) and traces \(t_l\) for mixed words outside \(V\).
There is one bounded operator \(B\) on the covering automorphic space with
\(BP\) trace class for the projection \(P\) onto `jointCoverBase`. For each
word the operator \(J_l=W_l B\), with \(W_l\) the ordered tame operator, acts
by convolution against \(k_l\) on the quotient by the split centre. Each
kernel is continuous and compactly supported. The trace formula is
\[
 t_l=\operatorname{jointMomentScale}(V,l)\,z\,\operatorname{tr}(J_l P).
\]
`jointCoverDiscrete_traceClass` gives trace class of \(J_l P\) by the ideal
property, with no bound uniform in \(l\) required.

`jointCoverPresentation` proves this for the genuine level traces with
\(z=\operatorname{jointCoverNormalization}\). Its hypotheses include
`KPGenuineLevelTraceClass` for the transferred archimedean operator, a
continuous compactly supported source, split scalar compatibility and
matching Schwartz–Bruhat tests at the selected places.

The initial operator is `jointCoverOperator` before tame insertions.
The selected finite actions commute across distinct places and with the
archimedean action. Thus `kpGenuineOutsideCompression_tests` applies, and
`jointCoverOperator_selected` gives the desired trace class after division
by the nonzero normalization. For each word, `jointStandardWord.matching`
uses `kpSphericalOrbitalTransfer` at the tame places. The corresponding
Schwartz property and the unit tail give compact support and continuity
before split averaging. `kpTraceNormalizedSplit_test` and
`fullCoverTest_normalized` transfer these properties to the averaged test.
Finally `jointTameOperator_word` identifies the product with the inserted
convolution, whose action and trace are `jointCoverOperator.apply` and
`genuineLevelTrace_global`.
