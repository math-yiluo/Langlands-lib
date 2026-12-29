# Trace of a sum of single insertions

`TensorInsertion.Statement` gives the algebraic calculation used when
the test in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.7.3, p. 1232, is decomposed over the places before
estimates (5)–(8). The two finite index sets \(I,J\) serve for the
displayed finite places and the infinite places.

Let \(A_s,B_s\) be finite-rank endomorphisms of complex vector spaces
\(E_s\) for \(s\in I\sqcup J\), with traces \(a_s,b_s\). The expression
`insert A B x` sums the pure tensors obtained by applying \(B_s\) at
one place and \(A_t\) at every other place to a family of vectors \(x\).
Let \(e:\bigotimes E_s\to V\) be an injective linear map. Suppose the
finite-rank operator \(T\) on \(V\) has image in the range of \(e\)
and satisfies
\[
 T(e(\otimes_s x_s))=z\,e(\operatorname{insert}(A,B,x)).
\]
Then
\[
 \operatorname{tr}T=z\left[
 \left(\sum_{i\in I} b_i\prod_{k\in I\setminus\{i\}} a_k\right)
 \prod_{j\in J}a_j+
 \prod_{i\in I}a_i
 \left(\sum_{j\in J} b_j\prod_{k\in J\setminus\{j\}} a_k\right)
 \right].
\]
In Lean the last product with its factor \(b_j\) is written as one
product over \(J\) using a conditional. The formula requires no
division by a local trace and allows either set of places to be empty.
The embedding and the action on pure tensors are hypotheses of this
calculation.
