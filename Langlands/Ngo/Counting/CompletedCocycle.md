# Frobenius conjugacy detects unramified equivalence

`CompletedCocycleStatement` gives a nonabelian criterion for the kernel
calculation of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 8.2.6, printed p. 144. It isolates the passage from a conjugator in
the completed group back to a Galois cochain.

Let \(G\) be an affine group of finite type over a nonarchimedean local
field \(F\). Write \(K\) for its separable closure, \(\Gamma\) for the
absolute Galois group, \(I\) for inertia and \(L\) for the completion
of \(K^I\). The orbit maps of the \(\Gamma\)-action on \(G(K)\) are
locally constant. Fix a lift \(D\) of geometric Frobenius, let \(s\) be
its action on \(G(L)\), and take the comparison
\(j:G(K)^I\to G(L)\) specified by `IsCompletedPointMap`.

Suppose \(z,w:\Gamma\to G(K)\) are locally constant left cocycles equal
to the identity on \(I\). Their values \(a=z(D)\) and \(b=w(D)\) lie in
\(G(K)^I\). Their cohomology classes coincide if and only if there is
\(g\in G(L)\) such that
\[
 j(b)=g^{-1}j(a)s(g).
\]
For every such \(g\) there is a unique \(u\in G(K)^I\) mapping to \(g\)
and satisfying \(w(v)=u^{-1}z(v)v(u)\) for every \(v\in\Gamma\).
Taking \(z=1\) detects the neutral class. The criterion concerns
cocycles already trivial on inertia and makes no assertion that every
element of \(G(L)\) represents a Galois cocycle.
