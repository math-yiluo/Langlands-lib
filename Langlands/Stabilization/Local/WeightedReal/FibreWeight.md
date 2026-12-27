# Transporting weights to the fibres of induction

`FibreWeightStatement` is a derived step for the descent identity in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, V.1.2, p. 471. It gives the `ActsFibrewise` condition used in
`FiniteLiftStatement` from identities of normalized maps before taking a
weighted limit. In the application to a face \(Q\) one uses the Levi roots,
the corresponding intersection of the active roots with those roots,
and the maps indexed by \(Q\cup S\), as in `leviBlockWeight`.
The compatibility of the normalized maps under induction in stages is an
input to this step.

Let \(R\) be a root set in a finite-dimensional real inner product space,
\(a\) a Levi space and \(A\subset R\) a set of roots nonzero on \(a\).
Use the same opposite pairs \(r_\alpha,s_\alpha\) for \(\alpha\in A\) in
both families below. Take a finite-dimensional subspace \(L\) of a
subspace \(F\) of a complex inner product space \(V\), and a bounded
complex linear map \(j:V\to L^2(X,\mu;Z)\) with \(Z\) a separable
complex normed space. Take any family of bounded complex linear maps
\(\ell_i:Z\to H_i\) into finite-dimensional complex inner product spaces.

For parameters \(y\in a^*\) take complex linear isometric isomorphisms
\(N_S(y):L\to K_S\) and \(M_{i,S}(y):H_i\to C_{i,S}\) into complex inner
product spaces. Assume `RankOneTransitions` and real analytic orbits for
each family on the parabolics of \((R,a)\). For each \(i\) and each such
\(S\), suppose there is a single map \(T:K_S\to (X\to C_{i,S})\) with
\[
 T(N_S(y)v)(k)=M_{i,S}(y)\ell_i((jv)(k))
\]
for every \(y,v\) and almost every \(k\). The null set may depend on
\(i,S,y,v\). No linearity or continuity of \(T\) is needed.

Fix any parameter \(x\), including a singular one, and let \(B,D_i\) be the
`continuedWeight` operators at \(x\) of \(N,M_i\), respectively. For every
\(v\in L\), almost everywhere in \(k\) one has **simultaneously for all** \(i\)
\[
 \ell_i((j Bv)(k))=D_i\ell_i((jv)(k)).
\]
Here \(L\) is included into \(V\) by the two given subspace inclusions.
Consequently, if \(W:U\to Z\) is linear on a subspace \(U\subset Z\) and
its graph consists exactly of the pairs \((y,z)\) such that
\(\ell_i z=D_i\ell_i y\) for every \(i\), this graph is closed and
\(W((jv)(k))=(jBv)(k)\) almost everywhere for each \(v\), including
membership of the input in \(U\). This maximal graph is the one in
`ClosedBlockWeightStatement` when the maps are the associated block
projections. The statement allows arbitrary index sets.
