# Proof of the smooth twisted trace criterion

`continuedTrace` proves [ContinuedTraceStatement](ContinuedTrace.md).
First consider a Hilbert representation \(\pi\) on \(V\) with admissibility
at the maximal compact subgroup \(K\) and a bound on \(K\)-type
multiplicities. The proof uses `kTypeTrace` to choose continuous maps
\(\ell_i:V\to H_i\) extending the algebraic projections of the \(K\)-finite
vectors onto their finite-dimensional isotypic blocks. Write
\(j_i:H_i\to V\) for the inclusions. The same maps give a diagonal trace
expansion for every trace class operator on \(V\).

## The normalized shift

Fix a unitary base parameter \(x\). For a smooth vector \(u\), write
\(F_S\) for its given meromorphic family in chamber \(S\) and \(P_S\)
for the return map. At \(\eta=\nu+C(\mathrm i\,e\Lambda)\) off the
exceptional divisors, apply the inverse of the base unitary to the
equation in `IsMeromorphicShift`. For each block and all sufficiently
small displacements this gives
\[
 \ell_i P_S F_S(\eta)
   =N_{i,S}(x)^{-1}N_{i,S}(x+\Lambda)\ell_i u .
\]
This step uses no value of \(F_S\) on an exceptional divisor.

Let \(q_\alpha\) be `axisRatio` for the two opposite factors and
\(v_\alpha=\operatorname{restrictedRoot}(a,\alpha)\). The scalar
correction in `canonicalFamily` for the constant family of ones is
\[
 p_S(\Lambda)=\prod_{\alpha\in A_0\cap S}
 \frac{q_\alpha\bigl(\mathrm i(x(v_\alpha)+\Lambda(v_\alpha)/2)\bigr)}
      {q_\alpha\bigl(\mathrm i x(v_\alpha)\bigr)} .
\]
Applying `AnalyticChambers.canonical` and fixing \(x\) gives real
analyticity of \(p_S\) at zero displacement even when the original
factors are singular. Multiplying the projection equation by \(p_S\)
gives `canonicalBlock` with identity end maps,
\[
 B_{i,S}(\Lambda)=p_S(\Lambda)N_{i,S}(x)^{-1}N_{i,S}(x+\Lambda).
\]
Thus `meromorphicChambers` gives `HasRayValues` for \(u\). There is a
regular direction \(\xi\) with chamber vectors \(c_S(t)\) meromorphic
at zero and satisfying \(\ell_i c_S(t)=B_{i,S}(t\xi)\ell_i u\) as
punctured germs. One direction serves all blocks, although the size of
the neighbourhood may depend on \(i\).

## The closed weight and convergence on every compatible ray

By `continuedWeight_spec`, the rank-one transitions and analytic chamber
maps give the operator norm limit on each block
\[
 M_i=\lim_{\substack{\Lambda\to 0\\\Lambda\ \mathrm{regular}}}
       \sum_S \theta_S(\Lambda)^{-1} B_{i,S}(\Lambda)
\]
at the chosen \(x\). This is `continuedWeight`. For these \(M_i\),
`closedBlockWeight` yields a closed linear operator \(W:D\to V\)
whose domain contains the \(K\)-finite vectors. Its graph satisfies
\[
 (u,w)\in\operatorname{graph}(W)
 \quad\Longleftrightarrow\quad
 \ell_i w=M_i\ell_i u\quad\text{for every }i .
\]

For any compatible ray and chamber vectors, `rayWeight` considers the
meromorphic sum \(h(t)=\sum_S\theta_S(t\xi)^{-1}c_S(t)\).
The block limits give \(\ell_i h(t)\to M_i\ell_i u\) for each \(i\).
A pole of \(h\) would have a nonzero leading coefficient killed by all
\(\ell_i\). The graph equation at input zero rules this out. Hence \(h\)
extends real analytically across zero and converges in Hilbert norm to
the extended value. Its projections place that value in the graph over
\(u\), so \(u\in D\) and the value is \(Wu\).

The proof uses `rayWeight` twice. Choosing one compatible ray for each
smooth vector proves that \(D\) contains all smooth vectors. Applying the
result to an arbitrary compatible ray gives the ray independence required
by `IsWeightValue`.

## Integrated action and trace

Write \(U(f)=\pi(f)\tau(\delta)\) for the integrated twisted action with
the given Haar measure. The two domain inclusions and closed graph allow
`smoothWeightedTrace` to give continuous linear maps \(f\mapsto A(f)\)
and \(f\mapsto L(f)\), with \(A(f)v=W(U(f)v)\), \(A(f)\) trace class
and \(L(f)=\operatorname{Tr}A(f)\). The integrated action sends each
\(\tau(\delta)v\) to a smooth vector by
`isSmoothVector_integratedManifoldTestAction`. The graph equations and
the ray argument therefore give `IsWeightValue` for \(U(f)v,A(f)v\).

Restricting the graph equations to \(j_i H_i\) gives
\(\ell_i A(f)j_i=M_i\ell_i U(f)j_i\). The trace expansion from
`closedBlockWeight` now gives the unordered sum
\[
 L(f)=\sum_i\operatorname{tr}_{H_i}\!\left(M_i\ell_i U(f)j_i\right).
\]
On left \(K\)-finite tests the finite-rank representative agrees with
\(A(f)\) on every vector because both are given by the same graph.
The uniqueness clause of `smoothWeightedTrace` shows that these tests
determine \(L\) among continuous linear functionals.

Finally `inducedMultiplicity` supplies admissibility at \(K\) and the
multiplicity bound for normalized induction from the given unitary
admissible representation of finite length. Its complex induction
exponent is arbitrary. The continuity above concerns the test function
at each fixed base parameter \(x\).
