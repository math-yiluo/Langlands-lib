# The full Levi for the central split Lie part

Let \(G\) be a real reductive group of inner type and \(P\) a parabolic pair.
If the split Lie part of \(P\) is the central split Lie algebra of \(G\), then
`ParabolicPair.leviSubgroup_eq_top_of_splitLiePart_eq` gives \(MA=G\).
Indeed, `adjoint_eq_self_of_mem_lieSplitComponent` gives trivial adjoint
action on the central split Lie algebra, so every \(g \in G\) satisfies the
defining condition for `P.leviSubgroup`.

The inclusion of the full Levi defines `ParabolicPair.fullLeviEquiv`, an
isomorphism of topological groups. Restriction along this inclusion and
extension along its inverse preserve the value of every continuous real
character at the corresponding element. It follows that \(M={}^{0}G\), and
`ParabolicPair.fullLeviZeroGroupEquiv` realizes this equality as a
topological group isomorphism \({}^{0}G \simeq M\).
