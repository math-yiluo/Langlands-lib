# Descent of invariant distributions through principal fiber integrals

Let \(j:H\to G\) be a homomorphism of topological groups with Borel
measurable structures. Suppose \(G\) and the space \(Y\) are locally
compact, Hausdorff and totally disconnected. Equip \(G\) with
two-sided Haar measure \(\mu_G\) and \(H\) with a right-invariant
measure \(\mu_H\). Let \(\beta\) be the action of \(H\) on \(Y\) by
homeomorphisms. Let \(\pi:G\times Y\to X\) be a surjection satisfying
\(\pi(kg,y)=\alpha(k)(\pi(g,y))\) for given homeomorphisms \(\alpha(k)\)
of \(X\).

Suppose the linear test map \(P\) satisfies
\[
 (Pa)(\pi(g,y))=\int_H a(gj(h),\beta(h^{-1})y)\,d\mu_H(h).
\]
For each distribution \(D\) on \(X\) invariant under the \(\alpha(k)\),
`principalDistributionDescent` gives a distribution \(R\) on \(Y\)
invariant under the \(\beta(h)\). For every product test \(a\),
\(D(Pa)=R(y\mapsto\int_G a(g,y)\,d\mu_G(g))\).

The fiber formula and left equivariance make \(D\circ P\) invariant
under left translation in the first coordinate. The Haar tensor
factorization gives its unique slice factor \(R\). Right invariance of
the measure on \(H\) makes \(P\) invariant under the diagonal
fiber symmetry \((g,y)\mapsto(gj(h),\beta(h^{-1})y)\). Right
invariance of ambient Haar then gives invariance of \(R\) under the
slice action. Tensor Fubini expresses the displayed evaluation.

This is the distribution descent step in Harish-Chandra, *Admissible
invariant distributions on reductive p-adic groups* (AMS, 1999),
Lemma 3.9, printed pp. 23–24, for a test map obtained by principal
fiber averaging.
