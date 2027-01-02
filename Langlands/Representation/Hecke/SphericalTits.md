# Transport from a Tits system

Suppose the group of a Tits system embeds in an ambient group, taking its
Borel subgroup onto the compact open level under consideration. A group
isomorphism identifies its Weyl group with the group of a gallery and matches
the simple generators. `exists_cosets` constructs the double coset data of
`SphericalAlcoveRules` from these hypotheses and a common positive simple
index, retaining a normalizer lift of each representative.

To prove `word_length`, subadditivity bounds gallery length by the length of
any word in the simple generators. Factoring off a simple generator decreasing
gallery length proves the other inequality by induction. Thus the increasing
step rule in `TitsSystemBruhat` applies. Inversion changes its left-handed
form into the required right-handed form. Also the union of the Borel and a
simple cell is a subgroup by the two possible outcomes of simple cell
multiplication and stability under inversion. Finally the image of a cell is
the double coset of any lifted representative. Injectivity of the embedding
and disjointness of the Bruhat cells give distinct double cosets.
