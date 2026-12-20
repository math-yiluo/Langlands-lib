# Scaled comparison of rational counts over finite extensions

`ScaledExtensionComparisonStatement` gives the form of Corollary 8.1.14
used in §8.6.8 of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
pp. 140–141 and 163. It allows two independent natural bases.

Take two actions of commutative group schemes \(G,G'\) on schemes \(X,X'\)
over the same finite field \(k\). All four schemes are locally of finite
type. For each action suppose that the geometric component group is
finitely generated, the geometric stabilizers are quasi-compact and a
discrete torsion-free lattice gives represented finite type fppf quotients
of both the group and the space. Take finite-order characters on the
geometric groups, invariant under geometric Frobenius, with values in the
units of a common characteristic zero field \(K\).

For each finite extension \(E/k\), the two `IsExtensionMass` predicates
each determine a unique scalar in \(K\). The first is
\[
 m_E=\#G^0(E)\sum_{[A]\in\pi_0([X/G](E))}
      \frac{\chi(p_A)}{\#\operatorname{Aut}(A)}.
\]
Here \(p_A\) takes the geometric Frobenius image of a section back to
the section and is transported to \(G(\bar k)\). Write \(m'_E\) for the
corresponding count for the other action.

Fix \(b,b'\in\mathbb N\). Suppose that for all extensions of sufficiently
large degree \(n=[E:k]\) there are masses satisfying
\[
 b^n m_E=(b')^n m'_E .
\]
Then this equality holds for any masses over every finite extension.
With \(b=1\) and \(b'=q^r\) the factor on the right is \(q^{rn}\) and
the conclusion over \(k\) has factor \(q^r\).

This statement combines `ExtensionMassStatement`, which identifies the
rational counts with the degree masses, and `ScaledDegreeComparisonStatement`,
which propagates the equality to every positive degree. The implication
uses the existence of a finite extension of \(k\) in each positive
degree. No division by a scale factor is needed.
