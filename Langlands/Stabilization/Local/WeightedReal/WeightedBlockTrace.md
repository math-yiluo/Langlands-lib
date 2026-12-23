# Weighted traces summed over compact types

Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.7 defines the weighted character by a trace on two-sided
compact-finite tests. Section 5.4 invokes the estimates of §5.2 for its
extension. In §5.2, formulas (2)–(3) and the bounds surrounding them
use compact types, polynomial growth of the weight and rapid decay of
the test operators. `WeightedBlockTraceStatement` isolates the summation
argument for a single test. The spectral factors in the resulting bound
are chosen for the estimate in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. I, V.1.2, pp. 470–471.

Let \(T\) be a complex vector space with a topological additive group
structure, for example the smooth compact tests with `testTopology`.
Write \(i\) for the representation index, \(v\in A\) for the coordinate
on the imaginary axis and \(k\) for a compact type. On the finite
dimensional Hilbert space \(V_{ik}\), write \(W_{ik}(v)\) for the
weight and \(U_{ik}(v,f)\) for the compressed test operator, linear
in \(f\in T\). Both are continuous in \(v\) for fixed \(f\).
`weightedBlock` takes the ordinary complex trace in the order
\[
   z_{ik}(v,f)=\operatorname{tr}_{V_{ik}}
             \bigl(W_{ik}(v)U_{ik}(v,f)\bigr).
\]
No boundedness of the weight on the whole Hilbert direct sum is needed.

Choose sizes \(r_i,w_k\ge1\), with \(\sum_k w_k^{-p}<\infty\)
for some natural \(p\). For instance, \(r_i\) can be one plus the norm
of the elliptic parameter. Set \(R=r_i(1+\|v\|)w_k\). Suppose that
both \(\dim V_{ik}\) and \(\|W_{ik}(v)\|\) are at most \(C R^D\)
for fixed \(C\ge0\) and natural \(D\), and that for each natural \(n\)
a continuous seminorm \(\alpha_n\) on \(T\) satisfies
\(\|U_{ik}(v,f)\|R^n\le\alpha_n(f)\) uniformly.

Then \(J_i(v,f)=\sum_k z_{ik}(v,f)\) converges absolutely, defines a
continuous linear form in \(f\), and is continuous in \(v\) for fixed
\(f\). If the compressed test operators vanish outside a finite set,
the result is the corresponding finite trace sum. For every natural
\(N\) a continuous seminorm \(\beta_N\) bounds both
\[
   |J_i(v,f)|r_i^N(1+\|v\|)^N,\qquad
   \Big(\sum_k |z_{ik}(v,f)|\Big)r_i^N(1+\|v\|)^N
\]
by \(\beta_N(f)\). The compact type decomposition, the estimates on
individual operators and the finite support property for compact-finite
tests have to be established in each application.
