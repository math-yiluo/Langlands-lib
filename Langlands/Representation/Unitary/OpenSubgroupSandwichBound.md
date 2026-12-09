# Smoothed operator bounds from an open subgroup of index two

Let \(G\) be a Borel topological group with a Haar measure \(\mu\) invariant on both sides, and let \(H\) be an open subgroup equal to \(G\) or of index two. Use the measure \(\nu\) pulled back from \(\mu\) by the inclusion of \(H\). Write \(\pi\) for a jointly continuous unitary Hilbert representation and \(\pi_G(f),\pi_H(f)\) for its integrated operators on the two groups.

`OpenSubgroupSandwichBoundStatement` fixes a family \(a_i\) in \(H\) and real weights \(w_i\). If for each fixed pair of continuous compactly supported tests \(F,L\) on \(H\) the norm of \(\pi_H(F)\pi(a_i)\pi_H(L)\) is bounded by \(B_{F,L}w_i\) with \(B_{F,L}\ge 0\), the analogous bound holds for every fixed pair of tests on \(G\). `openSubgroupSandwichBound` proves the statement.

The proof uses the Haar measure coset decomposition and the triangle inequality. If \(H=G\), the integrals agree with those on \(H\). In the index-two case choose a left complement \(pH\) for the left test and a right complement \(Hq\) for the right test. The subgroup is closed, so restrictions along the two coset maps preserve compact support. Left and right invariance give
\[
\pi_G(f)=\pi_H(f_0)+\pi(p)\pi_H(f_1),\qquad
\pi_G(g)=\pi_H(g_0)+\pi_H(g_1)\pi(q).
\]
Here \(f_0,g_0\) are the restrictions and \(f_1(x)=f(px)\), \(g_1(x)=g(xq)\) on \(H\). Expansion gives four subgroup products with the isometries on their outer sides. Taking norms and adding their four constants gives the bound.
