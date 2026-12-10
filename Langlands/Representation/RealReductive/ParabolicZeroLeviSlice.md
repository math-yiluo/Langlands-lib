# The zero group of the Levi factor \(M\)

Let \(P=MAN\) be the Langlands decomposition of a parabolic subgroup of a
linear real reductive group \(G\). The module
`Langlands.Representation.RealReductive.ParabolicLanglands` constructs the
continuous homomorphism \(MA\to M\) by subtracting the split coordinate.
The Langlands decomposition and the definition of the zero group are from
Wallach, *Real Reductive Groups I* (1988), §2.2.2 and §§2.2.6–2.2.7.

`HilbertRepresentationIsometry` proves `ParabolicPair.zeroLevi_zeroGroup_eq_top`,
which identifies \({}^{0}M\) with \(M\).
In Lean, the projection is the identity on \(M\) because the split
coordinate vanishes there. Composing a continuous character
\(\chi:M\to\mathbb R^\times\) with the projection extends it to \(MA\).
By the defining character condition on \(M\), the extended character
squares to \(1\) on \(M\), as does \(\chi\). The induced topological
group isomorphism `ParabolicPair.zeroLeviZeroGroupEquiv` has underlying
map the inclusion.

`ParabolicPair.zeroLeviSubgroup_le_zeroGroup` restricts each continuous
character of \(G\) to \(MA\) and again uses the defining condition on \(M\).
Thus elements of \(M\) belong to \({}^{0}G\) as well.
