# Recovering individual densities on the norm-one slice

The [alternating transform](ProductRealRotationTwistedSum.md) takes one coefficient per oriented class and gives values on the special component group. Plane signs map onto this group via the quotient by diagonal signs followed by `supportComponent`. `signSection` chooses the unique representative of a quotient class $r$ with sign $1$ on the distinguished plane. Indeed, the other signs are the relative signs in `rotationDualEquiv`, and `toRotationDual_signSection` gives the section identity.

For a plane sign array $V$, `recoverTrace` uses the Fourier coefficients

$$
D_X(V)=2^{-m}\sum_{r\in\mathrm{RotationDual}(m)} p_X(i(r)) V(\mathrm{signSection}(r)),
$$

where $i$ is `supportComponent` and $p_X$ is `alternatingPairing`. Write $A$ for the alternating transform evaluated on plane signs via the quotient. Assume that support signs give a bijection of the oriented classes with the allowed rotation signs. Reindexing the sum by $i$ proves $D(Ab)=b$ (`recoverTrace_transform`). An arbitrary $V$ may fail $A(D(V))=V$. For example, the reconstructed array is invariant under diagonal signs.

## Detecting the range by smooth tests

Fix reference lifts and row labels and a component $a$. For each $g$ on the norm-one slice let $V(g)$ be an array on plane signs. If the integrals against one smooth test $f$ give the [full sign trace sums](ProductRealRotationTraceTransform.md) at $a$, `traceTransform_recoverTrace` gives the individual traces on $f$ at $a^{-1}$ by integrating $f(g)D_X(V(g))$. This follows by commuting the finite sum with the integral and applying the left inverse. Both conclusions about integrals include absolute convergence.

For a group of inner type, `traceTransform_represents_iff` proves that the full identities on every smooth test hold exactly when

* $V(g)=A(D(V(g)))$ at almost every $g$, simultaneously on all signs, and
* the individual identities above hold on every smooth test.

In fact the individual identities imply the full identities for the reconstructed densities by [linearity under the integral](ProductRealRotationTraceDensity.md). Almost everywhere equality then suffices. Conversely, `ae_eq_of_traceIntegrals` separates the two scalar densities for each sign by smooth tests. There are finitely many signs, so their exceptional sets have null union.

To justify separation, `locallyIntegrable_iff_tests` uses `locallyIntegrable_of_integrable_testFunction` for one direction and continuity and compact support of the restricted tests for the other. As in `Langlands.RealReductive.ae_eq_of_hasTraceOn`, real smooth compactly supported functions on the norm-one slice extend to complex tests of trivial split character. Equality of the resulting integrals gives almost everywhere equality by `ae_eq_of_integral_contMDiff_smul_eq`. The argument applies to arbitrary common trace values on tests and uses no regularity assumption on the proposed densities.
