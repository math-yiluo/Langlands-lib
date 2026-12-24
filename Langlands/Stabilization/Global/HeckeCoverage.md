# Simultaneous transfer at one level

`HeckeCoverageStatement` supplies the `Covers` hypothesis in
`HeckeTwistedStatement`. The issue is how to use the transfers of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.7 (1), p. 1215, in X.8.1 (2), p. 1241, for a single test
of Arthur's (3.2.3) in *The endoscopic classification of representations*,
§3.2, pp. 134–137. The comparison below is internal to the two descriptions
of transfer.

For each datum `j`, let `M` be its `TransferTests`. The comparison
`OrbitalCharts` uses one linear evaluation from the **target** orbital
quotient to functions on the regular classes of the Hecke stage. The two
requirements on this evaluation are separate.

* On a function in the ambient chart, transfer its ordinary class using
  the rows multiplied by the local Whittaker scalars. Evaluating the result
  gives the endoscopic orbital values of the Hecke test.
* For each source test there is an ordinary Hecke test aligned with its
  spectral evaluation in the sense of `HeckeDiagram.Aligned`. Its stable
  orbital values are the evaluation of the class of the source test.

These hypotheses concern the realizations of the orbital integrals in the
Endoscopy programme and the ordinary discrete comparison. They impose no
equality of the two traces. The statement also assumes the Artin product
for the torus root numbers, the twisted product theorem and the Whittaker
and normalization comparisons. The finite places of nontrivial rescaling
must lie in `M.bad`. Thus the rescaled rows are valid. For every match at
any level, `HeckeNormalization.class_of_match` proves equality of the two
classes. It uses `Valid.matchesAt` on the displayed factors, then
`MatchingFamily.Inputs.matches_iff` on the restricted tensor product.
Applying the evaluation gives `Transfers`, including the choice of an
aligned test for the given representative.

`HeckeLevi.Cofinal` concerns only the ambient trace and labels of the
Trace Formula programme. It asks for `AtTest` at arbitrarily large levels
where the test is displayed with unit factors outside. The test chart and
the two exhaustion statements allow a choice containing the ambient
ramification set and the prescribed bad places. At that level \(V\) the
family condition `B.level` gives \(B.r(j)\subseteq V\) for every active
datum. Its transfer bad set lies in the union of the ambient ramification
set and \(B.r(j)\) by `B.Inputs`. The fixed-level existence clause of
`AdelicTransferTraceStatement` therefore applies simultaneously. This
argument permits the active set to change as \(V\) grows. It requires no
single finite set of data valid for all tests.
