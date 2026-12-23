# Closed realization of compact type weights

`ClosedBlockWeightStatement` gives a Hilbert space construction for the
passage from compact finite tests to smooth tests in Waldspurger, *La
formule des traces locale tordue*, §§2.7 and 5.4, and Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I,
V.1.2. It connects the block expansion in `KTypeTrace` to the closed
graph hypothesis in `SmoothWeightedTrace`.

Let \(V\) be a complex Hilbert space, \(F\subset V\) a linear subspace
with a group representation and \((p_i)\) a family as in `IsBlockFamily`.
Write \(V_i=p_i F\) with its inherited norm, \(e_i:V_i\to V\) for its
inclusion and \(\ell_i:V\to V_i\) for a continuous extension of \(p_i\)
with codomain restricted to its range. Suppose for every trace class
operator \(A\) we have the summation formula
\[
 \operatorname{tr} A=\sum_i \operatorname{tr}(\ell_i A e_i).
\]
This is the ordinary trace hypothesis supplied by `HasKTypeTraceExpansion`.

For arbitrary endomorphisms \(M_i\) of the finite dimensional blocks,
there is a closed linear operator \(W:D\to V\) with graph
\[
 (x,y)\in\operatorname{graph} W\quad\Longleftrightarrow\quad
 \ell_i y=M_i\ell_i x\quad\text{for every }i.
\]
Its domain contains \(F\), and \(W\) maps \(F\) into itself. If
\(\sum_i\|M_i\|\,\|\ell_i x\|\) is summable, then \(x\in D\),
\(Wx=\sum_i e_i M_i\ell_i x\), and \(\|Wx\|\) is at most the sum of
that majorant. This suffices for a smooth vector once summability is
known for that vector. For a bounded operator \(U\) with image in \(D\)
and trace class product \(A=WU\), the formula becomes
\[
 \operatorname{tr} A=\sum_i \operatorname{tr}(M_i\ell_i U e_i).
\]
All sums are limits over finite subsets of the index set. The block
norms need no common upper bound.
