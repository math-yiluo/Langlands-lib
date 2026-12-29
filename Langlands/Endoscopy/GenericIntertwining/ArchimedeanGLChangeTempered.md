# Temperedness under changes of general linear blocks

The changes of inducing data in AGIKMS, §1.7, use pullback to another
Levi subgroup and twisting. This module derives the preservation of the
tempered condition on the individual general linear factors from the
coefficient definition in `RealReductive.Tempered` and the group actions in
`ArchimedeanGLTransport`.

Let \(D\) be a `BlockChange` on \(\mathrm{GL}_n(F)\) whose group
substitution \(\alpha\) is involutive. Write \(\chi\) for its unitary
character, trivial on the unitary compact subgroup \(K\). For a real
reductive structure with this maximal compact, `BlockChange.tempered`
proves that an irreducible unitary tempered Hilbert representation
\(\pi\) remains so for the action
\[
  g\longmapsto \chi(g)\pi(\alpha(g)).
\]
This applies to the real and complex imaginary determinant twists,
the two inverse transpose substitutions and complex field conjugation.
The substitution alone must be involutive. There is no order restriction
on the character.

`BlockChange.finite_of_change` compares compact orbits on the same
Hilbert space. The substitution takes \(K\) into itself and squares to
the identity. The two orbits therefore agree and so do their spans.
Precomposition with \(\alpha\) preserves continuous real characters,
so `BlockChange.onZero` restricts \(\alpha\) to a topological group
automorphism of the zero group.

Given any Haar measure there, apply the original temperedness bound to
its pushforward by this automorphism. Pulling the coefficient back
gives an \(L^p\) function for every real \(p>2\). The coefficient of
the changed representation is continuous and has exactly the same
norm, since the scalar is unitary. This proves the required bound for
the given measure. `BlockChange.unitary` and `BlockChange.irreducible`
supply the remaining two properties.
