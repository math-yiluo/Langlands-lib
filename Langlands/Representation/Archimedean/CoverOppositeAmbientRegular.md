# Ambient regularity in a parabolic chamber

The split component acts on the ambient algebra by commutators.
These operators commute and are symmetric for the positive trace
inner product associated with the Cartan involution. Simultaneous
diagonalization decomposes the ambient algebra into finitely many
nonzero joint weight spaces. Each nonzero weight defines a hyperplane
in the split component. The complement of their union is dense, so
it intersects the open region on which the weights nonzero at the
original regular element retain their signs.

The pair `ambientRegularPair` uses a split element chosen in this
intersection. If an ambient element commutes with its exponential,
invariance of the trace pairing under opposite conjugations makes
that element orthogonal to the nonzero weight spaces. Commuting it
with any split element then gives a vector orthogonal to every weight
space. Positivity of the trace form forces this commutator to vanish.
The same centralizer property gives the regularity condition in
`ParabolicPair`.

The parabolic root spaces lie in the corresponding ambient weight
spaces. All parabolic roots are nonzero at the original regular
element, so their signs agree for the two pairs. The positive and
negative root sets, both nilradical subspaces, and the half sum of
positive roots therefore agree. Minimality is preserved since the
split component is unchanged.

This is a derived chamber choice for the opposite-chart argument in
Bernstein–Krötz, *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, arXiv:0812.1684v3, Theorems 12.2–12.3, pp. 57–60.
