# Proof of shell descent

`Langlands.Endoscopy.Tempered.shellDescent` proves `ShellDescentStatement`
(the statement module explains the hypotheses and its source, AGIKMS,
Appendix D.4). The two parts of `LocalHoweBounds N R` are the pointwise
concentration on \(N\) and the eventual finite-dimensional restriction at
the given level \(L\). Write \(b_{x,M}\) for the characteristic test of
\(x+M\). The auxiliary results are in the namespace `ShellDescent`.

The proof first equips \(Y\) with the instances that follow from finite
dimension over \(F\) with the module topology: a topological additive
group, local compactness, second countability and an exhaustion by compact
open subgroups (`locallyCompactSpace_of_finiteDimensional`,
`secondCountableTopology_of_finiteDimensional`,
`compactOpenExhaustion_of_finiteDimensional`).

## Killing an invariant test through its cosets

`ShellDescent.cosets` shows that a distribution \(T\) kills an
\(L\)-invariant test \(f\) if \(T(b_{x,L})=0\) for every \(x\) with
\(f(x)\ne0\). Multiplication by the indicator of the support of \(f\), a
locally constant function, fixes \(f\). It sends \(b_{x,L}\) to
\(b_{x,L}\) when \(f(x)\ne0\) and to zero otherwise, since \(f\) is
constant on \(x+L\). The coset tests span the \(L\)-invariant tests
(`latticeCosetSpan`), so \(T\) composed with this multiplication kills
every \(L\)-invariant test, and in particular \(T(f)=0\).

## Pointwise concentration

`ShellDescent.concentrates` gives the first part. A Schwartz–Bruhat test
\(f\) is invariant under some compact open subgroup \(M\) from the
exhaustion. If \(f\) vanishes on \(N\), its compact support is disjoint
from \(N\). Conic vanishing at exponent \(h=0\) for this compact set and
\(M\) gives an \(n_0\) with \(R_n(b_{x,M})=0\) for \(n\ge n_0\) whenever
\(x+M\) lies in the support. By `ShellDescent.cosets` at the level \(M\),
\(R_n(f)=0\) for \(n\ge n_0\).

## Reduction on the shell

The private predicate `Reduces` on a set \(S\) asks for integers \(a,b\)
such that whenever \(h\ge a\) and \(p^{h+1}x\in S\), a single
\(L\)-invariant test \(f\) with \(p^h y\in A\) whenever \(f(y)\ne0\)
satisfies
\[
    R_n(f)=R_n(b_{x,L})\qquad(n\ge b).
\]
`ShellDescent.uniform` proves it for the shell \(S=A\setminus pA\), which
is compact since \(A\) is compact and \(pA\) is open. By compactness it is
enough to prove it on a neighborhood within the shell of each point \(z\),
because the predicate passes to subsets and to finite unions with the
maxima of the thresholds.

* If \(z\in N\), the hypothesis `ShellAverages` gives a neighborhood
  \(V\), a compact \(K\subset G\) and a level \(M\) with the required
  tests for all large \(h\). `LatticeInvariance` for \(K\) and \(M\)
  makes each \(R_n\) with \(n\) large invariant in the required sense, so
  the identity \(T(f)=T(b_{x,L})\) applies to \(T=R_n\).
* If \(z\notin N\) (`offCone`), choose a compact neighborhood \(C\) of
  \(z\) disjoint from the closed set \(N\), and the threshold \(b\) of
  conic vanishing for \(C\) and \(L\). The map
  \((q,t,y)\mapsto q+ty\) is continuous and sends
  \(\{(z,0)\}\times L\) into the interior of \(C\). The generalized tube
  lemma gives neighborhoods \(V\) of \(z\) and \(D\) of \(0\in F\) with
  \(V+D\cdot L\subset C\). Since \(p^h\to0\), eventually
  \(p^{h+1}\in D\), and then \(p^{h+1}x\in V\) puts the whole coset
  \(p^{h+1}(x+L)\) into \(C\). Conic vanishing gives \(R_n(b_{x,L})=0\)
  for \(n\ge b\), so the zero test works.

## Finite-dimensional restriction

`ShellDescent.restrict` takes the integers \(a,b\) of the reduction. Let
\(J\) be the span of the \(R_n\) with \(n\ge b\); the reduction equations
hold for every \(T\in J\) by linearity. Suppose \(T\in J\) kills every
\(b_{x,L}\) with \(p^a x\in A\). By induction on \(m\), \(T\) kills every
\(b_{x,L}\) with \(p^{m+a}x\in A\). For the step, if
\(p^{m+a+1}x\in A\) but \(p^{m+a}x\notin A\), then \(p^{m+a+1}x\) lies in
the shell. The reduction with \(h=m+a\) gives a test \(f\) with
\(T(f)=T(b_{x,L})\) whose support lies where the induction hypothesis
applies, so `ShellDescent.cosets` gives \(T(f)=0\). Every \(x\) satisfies
\(p^{m+a}x\in A\) for some \(m\), since \(p^h x\to0\) and \(A\) is an open
neighborhood of zero. By `ShellDescent.cosets` once more, \(T\) kills all
\(L\)-invariant tests.

The private lemma `finiteRestriction` turns this into the dimension
bound. The map \(x\mapsto b_{x,L}\) is locally constant, so it has finite
image on the compact set \(\{x : p^a x\in A\}\). Evaluation at these
finitely many tests is injective on the restrictions of \(J\) to the
\(L\)-invariant tests by the preceding paragraph. Hence these restrictions
form a finite-dimensional space \(W\), and \(R_n\) restricts into \(W\)
for every \(n\ge b\).
