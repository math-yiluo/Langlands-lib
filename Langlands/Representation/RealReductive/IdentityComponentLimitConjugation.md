# Limits of discrete series under ambient conjugation

Suppose the norm-one slice of \(G^0\) is all of \(G^0\). For \(a\) in
the ambient maximal compact subgroup, pulling a limit representation back
by \(g \mapsto a^{-1}ga\) produces a limit for the Cartan and parameter
transported by \(a\). The function `identityComponentConjInfinitesimalCharacter`
pulls back the infinitesimal character along the center equivalence induced
by the inverse complex adjoint.

The proof transports the regular discrete series and its Haar measure,
the Harish-Chandra actions on the three spaces in the tensoring construction,
and the auxiliary highest-weight module. The complex adjoint maps root spaces
and their negatives to the corresponding spaces of the conjugate Cartan.
The map on Cartan forms preserves the weights, and conjugation on the
enveloping center gives the scalar action for the transported central
character. The pulled-back lowest-weight vector satisfies the transported
weight and annihilation identities. `IsTensoringImage.transport` then
supplies the tensoring condition.

For arbitrary \(g\) in the ambient group, the conjugate Hilbert action is
continuously equivalent to one obtained from a compact element. Parameter
transport preserves nondegeneracy, and continuous equivalence transfers the
limit data to the conjugate by \(g\).
