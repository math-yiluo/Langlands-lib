# Full geometric-lemma pieces for isomorphic Levis

Consider the represented geometric lemma for `P = MN` and `Q = LU`. Let `z`
represent a double coset in `P(F) \ G(F) / Q(F)`. Suppose that the first
intersection parabolic `P' = M ∩ zQz⁻¹` is all of `M`, and that the original
Levi schemes `L` and `M` are isomorphic. This applies when they represent the
same literal Levi of two semistandard parabolics.

The Levi inclusion `M' → P'` is an isomorphism because `P' → M` is an
isomorphism and `M` is reductive. The intersection isomorphism `φ : L' ≅ M'`
then identifies `L'` with `M`. The target inclusion `L' → Q' → L` becomes
a closed endomorphism of `L` through the given isomorphism `L ≅ M`. A closed
endomorphism of a connected reductive group is an isomorphism by
`IsConnectedReductive.isIso_of_isClosedSubgroup`. Consequently the two
target inclusions are both isomorphisms.

`fullPieceLeviIso` is the composite of the inverse target inclusion, `φ`
and the source inclusion. The compatibility of `φ` with the ambient group
identifies this composite with conjugation by `z`. `fullPieceRepEquiv`
uses evaluation at identity for induction along the full target Levi
and `fullLeviJacquetEquiv` for restriction along the full source Levi.
Their action formulas show that the geometric piece is the pullback of
the inducing representation along `fullPieceLeviIso`. Since pullback
along a surjection preserves representation length, this piece has
length one whenever the inducing representation is irreducible.

The construction combines the represented graded piece of the geometric
lemma with the full-intersection argument in
`SelfIntersectionPiece`.
In Waldspurger's weak Jacquet calculation, these are the surviving pieces
for equal original Levis (Lemma III.3.2 and the proof of Proposition V.1.1).
[`SelfIntersectionPiece`](SelfIntersectionPiece.md),
[La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)
