# Levi invariants of the compact-open completion

The Hom calculation following VI.9.7 of David Renard,
*Représentations des groupes réductifs p-adiques*, French edition of
9 July 2026, passes from maps out of an inflated Levi representation
to maps into the unipotent invariants of the ambient completion
(printed p. 206 / PDF p. 212). The comparison here identifies the
two constructions of those invariants and gives the smooth Levi
version used in the calculation.

Let \(P=M\ltimes U\) be a semidirect decomposition of subgroups of a
topological group \(G\). An algebraic representation of \(G\)
restricted to \(P\) has the same \(U\)-fixed vectors when fixedness
is tested in \(G\) or in \(P\): the two tests use the same translation
for each element of \(U\). On the ambient compact-open completion
this equality identifies the invariant submodule of the restriction
with `CompactCompletion.completionFixed`. The action on the first
submodule uses the inverse of \(P/U \simeq M\). This inverse sends
\(m\) to the class of its Levi representative in \(P\), so both
actions translate the family by \(m\).
`completionLeviInvariantsIso` uses this equality of submodules and
keeps the underlying family. The comparison commutes with
intertwiners because both functors apply them coordinate by
coordinate.

When the Levi projection is continuous,
`smoothLeviCompletionInvariantsIso` compares taking smooth Levi
invariants after smoothing the \(P\)-restriction with taking the
Levi smooth part of the ambient \(U\)-fixed completion. It first
applies `smoothLeviInvariantsIso` to remove the intermediate
\(P\)-smoothing, then applies `completionLeviInvariantsIso` under
the Levi smooth-part functor. These comparisons use the actual
compatible families and the subgroup topologies.
