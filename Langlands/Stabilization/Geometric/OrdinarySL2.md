# The diagonal torus term in the ordinary trace step for split \(SL_2\)

`OrdinarySL2Statement` specializes James Arthur, *A stable trace
formula I. General expansions*, §10, Theorem 10.1, (10.1)–(10.9),
pp. 131–136. The dimension argument and the computation for this group
are derived applications.

`SL2Diagonal` identifies the single ambient component with split
\(SL_2\) over the number field and the single Levi component with the
diagonal torus. The embedding commutes with these isomorphisms and the
standard diagonal inclusion. The central torus is trivial on all test
schemes and its character is trivial. The proper Levi list consists of
this one Levi \(M\), and its marked Weyl action is the singleton action
of the rational normalizer modulo the diagonal torus with the projection
of `SplitIdentity.weyl`. These identifications are part of the input.

Use an ordinary family with `Inputs`, a solution with levels, the
invariant trace, and the auxiliary traces. The smaller full residuals
are stable. The hypotheses `TraceInputs` of `OrdinaryLeviExpansion`
include the smaller stable expansions on matched tests, stability of
the smaller orbital residuals on auxiliaries and proper Levis, the
support and transport data, the local identities and the invariant
expansion. The statement gives quasi-splitness of the ambient group,
emptiness of the proper endoscopic list of \(M\), and emptiness of
the proper Levi lists of the immediate auxiliary groups.

The unique trace step retains `TraceExpansions`. Its combination
(10.6) vanishes. For every test \(f\), all three expressions of
`SL2LeviData` agree, namely the weighted orbital expression on \(M\),
its identity-datum transfer, and the stable weighted expression \(s(f)\)
on the same datum. Thus

\[
 I^{\mathcal E}(f)-I^{\mathcal E}_{\rm orb}(f)
   =\tfrac12 s(f)=S^G(f)-S^G_{\rm orb}(f).
\]

The order of the rational Weyl group is two. Each side of the marked
identity pair has one label. Its group, Levi and extension coefficients
are one. The left sum equals the stable difference and subtracting
that difference from the right sum gives zero. The half comes from the
ambient Weyl ratio, using the convention of pp. 135–136 for (10.3).
These equalities do not require `StableLocal`. The general stability
conclusion in `TraceExpansions` retains that extra hypothesis.
