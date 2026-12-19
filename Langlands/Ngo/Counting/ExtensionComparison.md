# Comparing rational counts over finite extensions

`ExtensionComparisonStatement` states the rational quotient version of
Corollary 8.1.14 in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
pp. 140–141. It gives the conclusion over every finite extension,
including the ground field.

Consider two actions of commutative group schemes \(G,G'\) on schemes
\(X,X'\) over the same finite field \(k\), all locally of finite type.
For each action assume finitely generated geometric component group,
quasi-compact geometric stabilizers and represented finite type quotients
of the group and the scheme by a discrete torsion-free lattice. Fix a
character of finite order on each geometric group, invariant under
geometric Frobenius, with values in the units of a common field of
characteristic zero.

For each finite extension \(E/k\) the two `IsExtensionMass` predicates
each specify a unique scalar. For the first action this is
\[
 \#G^0(E)\sum_{[A]\in\pi_0([X/G](E))}
       \frac{\chi(p_A)}{\#\operatorname{Aut}(A)},
\]
where \(p_A\) takes the geometric Frobenius image of a section back to
that section, viewed in \(G(\bar k)\). The second count uses its own
neutral group and character. If a common scalar exists for all extensions
of degree at least \(N\), it exists uniquely for every finite extension.

This is the combination of `ExtensionMassStatement`, which identifies
each rational count with the geometric count in degree \([E:k]\), and
`FiniteQuotientComparisonStatement`, which descends equality in large
degrees to every positive degree. Every positive integer occurs as the
degree of a finite extension of \(k\). This module states the result
without a proof.
