# Uniqueness of the compact-complement type

The multiplier-one product and infinitesimal character condition in
Kottwitz's packet occur in Section 1 of *On the λ-adic representations
associated to some simple Shimura varieties* (1992), printed pp. 655 and 657.
The compact-complement types carried by packet members are determined by
the prescribed infinitesimal character at the positive-definite places.

`HarrisCompactTypeUniquenessStatement` compares irreducible
finite-dimensional complement subrepresentations of the full
compact-finite spaces for a finite signature index type. Both full Lie
actions must share the infinitesimal character of the same Lie action
on a nonzero coefficient space. The proposition gives a complex linear
equivalence intertwining the two compact-complement group actions.

Each subrepresentation has a simple action of the product of the compact
matrix Lie factors. The prescribed coefficient action gives the same
enveloping-center scalar at each place in both actions. Nonvanishing of the
coefficient space ensures that the scalar is unique.

In either product Lie representation, an eigenspace of maximal real part
for the tuple of grading diagonals contains a simultaneous highest vector.
All strictly upper triangular matrix units raise the grading, and hence
kill this eigenspace. The diagonal units commute and preserve the
eigenspace, so one can choose a common eigenvector for them there.
The finite-dimensional \(\mathfrak{sl}_2\) calculation on each pair of
matrix coordinates makes each diagonal highest weight weakly decreasing
in real part.

At each place, common infinitesimal character gives a permutation between
the shifted highest-weight lists. Their real parts are strictly decreasing,
so the lists agree in their original order. Order the product matrix units
by their grades. The common highest weight then gives matching scalar
actions on the nonnegative-grade matrix units, and
`exists_intertwiner_of_matching_highest_vectors` gives a product Lie
equivalence. The exponential intertwiner comparison gives the compact
group equivalence.
