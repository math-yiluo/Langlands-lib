# Nested finite jets of compactly supported slices

Let \(V,W,X\) be real normed spaces, \(s\subset V\) open, and \(F\) a
complex Banach space with a compatible real scalar action. Let \(A(v,w,x)\)
be jointly real smooth on \(s\times(W\times X)\) with values in \(F\).
Assume it vanishes there whenever \(w\) leaves a fixed compact \(K_W\) or
\(x\) leaves a fixed compact \(K_X\). One can take a finite \(X\)-jet at
each \((v,w)\) and then a finite \(W\)-jet with values in the \(X\)-jet space.

`exists_contDiffOn_nestedCompactTestJetSlice` constructs this nested jet as a
family on \(s\) that is real smooth in the nested jet norm. The proof applies
`contDiffOn_compactTestJetSlice` first with parameters \((v,w)\). The inner
jet space is closed in the finite product of the Banach spaces of derivative
coordinates, hence complete for the second application of the slice theorem.
Each \(X\)-evaluation of the resulting slice vanishes off \(K_W\), so separation
by evaluations gives the support condition for applying the theorem in \(w\).

`nestedCompactTestJetEval` composes the two continuous linear point evaluations.
On the constructed family it recovers \(A(v,w,x)\). Evaluations at all pairs
separate the nested jets by two applications of `compactTestJetEval_separates`.
