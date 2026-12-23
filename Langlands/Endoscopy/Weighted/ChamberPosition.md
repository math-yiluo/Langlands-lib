# Rational placement in the pinned torus

`DiagramPinned.Placement` records a rational conjugating element and an
actual factorization through the pinned torus. This is an auxiliary
construction for choosing the good position of Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §4.3, p. 142, before forming the family
of §5.4. It uses the rational chamber, without requiring a split group.

`exists_axis` uses the sum of the positive coroots as in
`quasiSplit_of_rationalChamber`. Its pairing with every root is twice
the height, so the corresponding standard Levi has no roots. Its group
is a torus. The pinned torus factors through this Levi by commutativity.
Maximality, descended from the splitting field, makes this factor map an
isomorphism. Any maximal split torus through the defining rational
cocharacter therefore has centralizer contained in the pinned torus.

For `exists_placement`, choose a maximal split torus inside the given
maximally split maximal torus. Rational conjugacy takes the split torus
to the one just constructed. The entire conjugated torus centralizes
that split torus, hence factors through the pinned torus. The containment
and factorization are on group schemes.
