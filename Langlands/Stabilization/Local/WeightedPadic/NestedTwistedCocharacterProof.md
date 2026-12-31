# Dominant combinations for successive twisted parabolics

`nestedTwistedCocharacter` starts with the invariant central cocharacter of
each given Levi chart, supplied by `LeviCoordinates.exists_invariantCocharacter`.
Write $ξ$ for the image of the outer cocharacter in $G$ and $ν$ for the image
of the inner one in $M$. Their centralizers are represented by the two
Levi embeddings $i$ and $j$, by `LeviCoordinates.leviRepresents`.

The image of $ν$ in $G$ commutes with $ξ$. Choose a sufficiently large
integer $k$ by `Dynamic.exists_dominant_inclusions` and use the cocharacter
$ψ(t)=ξ(t^k)i(ν(t))$. The twisted adjoint action at a point of the small
Levi fixes both factors. Indeed, centrality and invariance imply fixedness
with respect to every translated twist in the corresponding Levi, and
`LeviCoordinates.leviSquare` carries these identities through the embeddings.
On each test scheme the two factors therefore belong to the fixed subgroup,
which also contains their product.

`Dynamic.realization_cocharacterCombination_of_inclusions` identifies the
centralizer with the image of the inner centralizer under $i$, and the two
other dynamic functors with extensions from the outer centralizer. The
identification of the unipotent radical of a reductive dynamic parabolic
applies to both given charts. Substituting those radical equalities, the
product description of the extensions gives the asserted formulas on every
test scheme. The composite closed subgroup map is monic, so the equality of
images also gives the claimed centralizer representation.
