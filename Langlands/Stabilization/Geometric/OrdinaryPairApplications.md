# Pair classes for the ordinary trace and enlarged level

`OrdinaryPairApplicationsStatement` supplies the `support` and `pairs`
fields of `TraceData.Rows` and `StableLevels.ComparisonRows` from
ordinary solutions. These are the applications of the change of indices
of Lemma 10.2 in James Arthur, *A stable trace formula I. General
expansions*, §10, pp. 132–135, (10.5)–(10.8), and pp. 139–140,
(10.12). The coefficient normalization is that of §7, pp. 90–97.

Fix two ordinary families over the same number field, each satisfying
`OrdinaryFamily.Inputs`, and a solution for each. The first solution
gives the Levi systems, auxiliary settings and levels. Use the second
for the realization on the extension side. The families may coincide.
For each pair class use `OrdinaryOrbits`, including the orbit labels,
the two Weyl ratios and the global weights.

## Inputs before summation

`StableTest` bundles the entire coefficient problem, a domain in its
extended basis and the local value on that domain. Its `term` uses
the residual coordinate of the specified range. `Realizes` requires
compatible invariant and transfer data (`CompatibleChoices`) and a
comparison of individual labels as in `OrdinaryOrbits.Rows`. The
left problem, domain and values together must equal the given
`StableTest` for each left label. The right coefficients must be the
residual coordinates of the second solution. This includes the local
scaling law and the vanishing of one factor off the image of the
injection in `matchRow`. Assume finite support of the products in
each specified left test.

## Applications

In each case the equivalence `prime` identifies the prime Levi indices
over \(e\) with the indices of the next setting for \(e\).

* For the trace, take `TraceData` on a family closed under the proper
  auxiliary groups and tests \(g_e\) there. Use `InnerLevis` and
  `StableLocal` on those groups. The former identifies the inner
  Levi systems with members of the solution, with orbital stability
  and nonzero auxiliary weights there. The latter includes vanishing
  for proper data. The left test uses the actual Levi, the induced
  stable domain and the identity-datum value at \(g_e\). Use the
  orbital range. The class values on the left are then the evaluations
  of the full stable rows at \(g_e\).
* For the enlarged level \(S\supseteq V\), take tests on the Levis of
  the proper auxiliary groups and the chosen unramified functions
  from `StableLevels`. Require `StableInputs` there, including the
  smaller elliptic vanishing and largeness on the given tests. The
  left test uses the enlarged coefficient problem of the Levi, its
  stable basis and `levelStableValue`. Use the elliptic range. The
  class values on the left are now `stableSummand` on the original
  places with the unramified coefficients included.

Both conclusions give finite support for the right products and
existence of the indicated `PairClasses` with the auxiliary group
weights of the first family. Matching of \(g_e\), the constant term
condition on the Levi tests and the other local and Weyl identifications
of the inductions are separate from these two fields.
