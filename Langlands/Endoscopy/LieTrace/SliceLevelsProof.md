# Refining a period by the transverse coordinates

`sliceLevels` proves `SliceLevelsStatement`. Let \(P\) be projection
onto \(W\) along \(T\), and let \(c_i(x)\) be the \(i\)-th coordinate of
\(Px\) in the given basis. Take \(M\) to consist of the \(x\in L\)
satisfying
\[
 (t^n c_i(x))b_i\in L\qquad\text{for all } i,\ n\ge0.
\]
These additive conditions define a subgroup. The set consisting of all
powers \(t^n\) together with zero is compact by convergence. For each
index the tube lemma applied to \((a,x)\mapsto (a c_i(x))b_i\) gives a
neighborhood of zero satisfying the condition simultaneously for all
powers. There are only finitely many indices, so \(M\) is open. It is
therefore closed and is compact as a closed subset of \(L\).

For \(x\in M\), summing the defining conditions with \(n=m_i\) shows
that \(g^{-1}Px\in L\). Evaluating on the basis gives
\(c_i(g^{-1}Px)=t^{m_i}c_i(x)\). Using the conditions at \(n+m_i\)
shows that \(g^{-1}Px\in M\). Consequently \(g^{-1}x\) is congruent
modulo \(M\) to \(g^{-1}(x-Px)\in T\).

Take \(E=M+g^{-1}M\) and \(E'=gE\). Both are compact by continuity and
open because both contain \(M\). The congruence just proved covers
\(E\) by the open sets \(\{x:y-x\in M\}\) indexed by \(y\in T\).
Compactness gives the desired finite set of indices.
