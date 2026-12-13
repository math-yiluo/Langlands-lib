# Columns of the integrated actions

`kpDiscreteManifoldMomentReduction` proves the
[Lie group reduction](KPDiscreteManifoldMomentReductionStatement.md).
Write $A_k(t)$ for the integrated action of a smooth compactly supported
complex test on $G$, and choose a Hilbert basis $b_{kj}$ for each space.
The map into the Hilbert sum is
$$
 u_k(t)=(A_k(t)b_{kj})_j.
$$
The diagonal entries of $A_k(t)^* A_k(t)$ in this basis are
$\|A_k(t)b_{kj}\|^2$. The trace-class hypothesis and `operatorTraceBasis`
give both summability and the identity
$\operatorname{tr}(A_k(t)^* A_k(t))=\|u_k(t)\|^2$. The columns are linear
in the test. The formula `integratedManifoldTestAction_leftTranslate` gives
the simultaneous translation property with one left translate of $t$.

Each space is nonzero by irreducibility. Choose a basis vector $v$. If all
integrated operators killed $v$, the continuous function
$g\mapsto\sigma_k(g)v$ would integrate to zero against all smooth compactly
supported real tests, viewed as complex tests. The manifold version of the
fundamental lemma of the calculus of variations gives vanishing almost
everywhere. Haar measure is positive on open sets, so continuity gives
vanishing at the identity, contradicting $v\ne 0$.

A nonzero bounded intertwiner yields an intertwining linear isometric
equivalence by `exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner`.
This equivalence commutes with integration of the actions by the continuous
linear map rule for the Bochner integral. Evaluate the target trace in the
transported source basis using `isometryHilbertBasis`. All squared column
norms agree term by term, giving equality of the two trace values and hence
of the two norm functions. Finally substitute the squared norms in the
assumed signed Hecke moments. This keeps the original labels and phases.

## Ordinary test traces

`KPDiscreteSquareComparison.of_manifold_traces` starts instead from signed
moments of ordinary smooth-test traces. Here the Lie group is modeled on a
finite-dimensional real vector space, has finitely many connected components
and carries inversion-invariant Haar measure. Each irreducible unitary
representation is admissible on a common compact subgroup.

For any test $t$ the convolution $t^* * t$, where
$t^*(g)=\overline{t(g^{-1})}$, is again a smooth compactly supported test.
By `gardingIntegral_convolution` and `inner_adjointGardingIntegral` it acts
by $A_k(t)^* A_k(t)$ for every index at once. The integrated action of
this test is trace class by `isTraceClass_integratedAction_of_finiteComponents`.
Substitution in the ordinary trace identities gives the hypotheses of the
Lie group reduction.
