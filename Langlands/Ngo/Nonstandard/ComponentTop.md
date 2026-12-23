# The component basis and the finite quotient action

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.5.4 and Proposition 6.5.1, a pointed component sheaf is a quotient of the constant cocharacter lattice. The top sheaf of the Picard open has a trace description in terms of these components. This module gives the algebraic consequence for the [pointed action](PointedStableAction.md).

For a cocharacter lattice $M$ and relations $N_x$ at a geometric fibre, `HasTranslationBasis` uses a basis indexed by $M/N_x$. The action of $m$ takes the vector of the neutral class to the vector of the class of $m$. The trace takes every basis vector to one in the chosen coefficient coordinates. `IsComponentTop` imposes this condition on each geometric fibre using the canonical coordinates of the regular coefficient module. In particular the basis can vary as the relations change.

`HasOrbitTrace.of_basis` takes a vector whose orbit is a basis and makes it a map from the coefficient line by scalar multiplication. Trace composed with each translate is the identity by linearity. Two maps out of the module agreeing on the translates agree on the basis by evaluation at one, so they coincide.

`IsComponentTop.hasFiberOrbitTrace` applies this calculation if the lattice action factors through $M/nM$. Every element of this quotient lifts to a cocharacter, so every translate belongs to the basis. Every class in $M/N_x$ also lifts to a cocharacter, so all basis vectors occur. `IsComponentTop.of_sections` supplies the required compatibility when the original action comes from global sections of the component sheaf, using the commutative triangle of the [component reduction](ComponentExponent.md). The result is exactly the [geometric orbit and trace hypothesis](StableTopFiber.md) for the reduced action.

This argument assumes the component description of the fibres and the trace map. It proves the consequence for the stable top independently of the construction of the Picard open.
