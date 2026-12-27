# The topology on a family of regular stable classes

This is a topological lemma for the localization of stable orbital sums in
ordinary Lie transfer. It is an internal step toward the transfer of tests
used in AGIKMS, Appendix D.3, pp. 183–185. It gives a concrete choice of the
invariant in `OrdinaryIntegrals`.

Let $H$ be a connected reductive group over a nonarchimedean local field
$F$ of characteristic zero and $K/F$ a field extension. In `stableSetoid`
two rational Lie algebra points are equivalent when they become conjugate
under $H(K)$. The map `stableProjection` takes a point to its class in
the topological quotient of $\mathfrak h(F)$ by this relation. In particular
one can use an algebraic closure for $K$.

Fix a transversal `E` of rational Cartans and a continuous family of points
$p\colon\Omega\to\mathfrak h(F)$ in distinct classes. Assume that every
rational member of any class represented by $p$ is regular. On each Cartan
of `E`, at each point $z$ in the class of $p(w)$, suppose there is a map
$r$ from that Cartan to $\Omega$, continuous at $z$, such that $r(z)=w$
and every $v$ sufficiently close to $z$ lies in the class of $p(r(v))$.

`StableParametersStatement` says that $w\mapsto[p(w)]$ is an open
embedding into the quotient. The local recovery hypothesis only concerns
the Cartans. There is no separation hypothesis on the quotient topology.
