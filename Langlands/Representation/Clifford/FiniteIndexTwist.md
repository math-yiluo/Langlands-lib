# Character twists from intertwiners at finite index

Let \(N\) be a normal subgroup of finite index in \(G\) such that \(G/N\)
is abelian. `exists_twist_intertwining_of_finiteIndex` takes a nonzero
intertwiner between the \(N\)-restrictions of two complex representations
and produces a nonzero \(G\)-intertwiner into a character twist of the
second representation by a character trivial on \(N\).

The action on linear maps is \(f\mapsto \tau(g)f\beta(g^{-1})\).
An \(N\)-intertwiner is fixed by \(N\) under this action, and normality
ensures that each translate is again fixed by \(N\). The span `restrictedIntertwinerOrbit` of the
translates is thus a nonzero finite-dimensional representation on
which \(G/N\) acts. The commuting operators on this span have a
common eigenline over \(\mathbb C\). The inverse eigencharacter is
the twist character, and the eigenvector gives the intertwiner.
The finite-dimensional step concerns only the span of translates.

`exists_twist_equiv_of_finiteIndex` assumes both inputs irreducible.
Twisting preserves irreducibility, so the nonzero map is an equivariant
linear equivalence.
