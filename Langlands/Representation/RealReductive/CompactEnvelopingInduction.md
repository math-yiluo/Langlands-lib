# Enveloping induction from a compact pair

Let `E` be a module for the compact pair \((\mathfrak k_{\mathbb C},K)\)
of a real reductive group. `CompactEnvelopingInduction.Space E` is the
balanced tensor product \(U(\mathfrak g_{\mathbb C})\otimes_{U(\mathfrak
k_{\mathbb C})}E\). The algebra map on the right is induced by the
inclusion of the complexified compact Lie algebra. The left
enveloping action induces the action of \(\mathfrak g_{\mathbb C}\).

The diagonal action of \(K\) uses the enveloping adjoint action on the
first factor and the given action on \(E\). The compact actions on
the inclusion and the coefficient operators are compatible with
the adjoint action on \(U(\mathfrak k_{\mathbb C})\). Lean checks
both identities on Lie generators by the universal property of the
enveloping algebra. As a result, translating a balancing relation by
an element of \(K\) produces another balancing relation, so the group
action descends to the quotient.

The construction is the algebraic induction from compact types in the
framework of Wallach, *Real Reductive Groups I* (1988), §3.9.7–§3.9.9,
printed pp. 101–103.
