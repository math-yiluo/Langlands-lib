# Specializing compact adjunction at zero

This is a compact-picture continuation argument for two parabolics with the
same Levi. Its intended use is the comparison of normalized intertwining
operators as in AGIKMS v3 §1.7 and §§2.1–2.3. For the general adjoint
formalism see Arthur (2013) §2.3, pp. 82–83, (2.3.8)–(2.3.10) and
Proposition 2.3.1 under its hypotheses. We derive the specialization from
explicit hypotheses on a complex line.

Fix a compact subgroup $K$, a Borel measure finite on compact sets and
an invariant positive form $b$ on the common carrier. `compactTest` is the
linear functional $g\mapsto\int_K b(f(k),g(k))\,d\mu(k)$ for a fixed
section $f$. It works across different inducing parameters. The integrand
is locally constant, hence integrable on $K$, and the second argument is
linear. The functional is constant along flat families. More generally,
`HolomorphicEntryAt.analytic_test` evaluates a holomorphic entry against a
family of functionals analytic on flat inputs using its finite expansion.

Suppose $J_z,L_z$ are opposite meromorphic entries, holomorphic at zero,
and both parabolics allow flat extensions. Take flat extensions $f,g$ of
arbitrary vectors at zero. The scalar functions
$$
 x(z)=\int_K b(g_0(k),(J_z f_z)(k))\,d\mu(k),\qquad
 y(z)=\int_K b(f_0(k),(L_z g_z)(k))\,d\mu(k)
$$
are meromorphic on the line and continuous at zero. Compact adjunction on
a set accumulating at a finite point gives $x(z)=\overline{y(-\bar z)}$
there, by conjugate symmetry and flatness. Meromorphic uniqueness gives
this equality on a punctured neighborhood, and the reflection lemma gives
it at zero. Conjugating back yields `IsCompactAdjoint.specialize` on the
original sections. No norm or completeness on the inducing carrier is needed.
