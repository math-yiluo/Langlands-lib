# Connected families in a regular Lie centralizer

`RegularCentralizerPathsStatement` is a geometric point formulation of the
component problem in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§2.3, Corollaire 2.3.2, p. 32. Use a split pinning over an algebraically closed
field satisfying `GoodCharacteristic`. Let \(X\) be a Lie element and \(H\)
a representative of `Lie.elementCentralizer G X` of dimension equal to the
rank of the character lattice of the pinned torus.

The assertion asks for every rational point of the centralizer to be joined
to a point of the scheme-theoretic centre by a finite chain of connected
families in the centralizer functor. Here `JoinedByFamilies` allows a different
parameter scheme at each step. This is an auxiliary criterion for the
surjectivity claim. It does not specify the parameter schemes or assert that
the centre is connected.
