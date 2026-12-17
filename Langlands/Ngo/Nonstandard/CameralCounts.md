# Stable orbital comparison via counts for cameral tori

The paragraph preceding Theorem 1.12.7 in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, p. 25, matches Haar measures on corresponding
centralizers via the isogeny of twisted tori. Proposition 8.2.5 gives the
local mass formula. This module combines their local ingredients for two
cameral tori equipped with [Picard presentations](PicardPresentation.md).
In the application to Lie algebras, the identification of these tori with
the relevant stabilizers and the construction of those presentations are
separate geometric inputs.

`CameralCountComparison ψ g J K 𝓙 𝓚 m n` asks for
[simultaneous charts](CameralCharacters.md) of the tori `J` and `K` and
a morphism `p` realizing a multiple of the rational character pullback
in those charts. The multiplier must be prime to the residue characteristic.
The morphism must satisfy `BalancedPicardCount 𝓙 𝓚 p m n`. This last
condition compares the two counts after scaling by the indices of the
intersection of the image and target integral subgroups and by the size
of the kernel in the first integral subgroup. The relation uses no Haar
measure.

The cameral groups over a field are locally of finite type by the
multiplicative type criterion. For a nonarchimedean local field let `P`
and `Q` be presentations with compatible measures in the sense of
`CameralHaar`. The lemma `cameralCountComparison_of_orbital` derives
the count relation from `P.orbital = Q.orbital`. The witness to measure
compatibility supplies charts, and `balancedPicardCount_of_paired`
supplies a suitable morphism and the equivalence in those coordinates.

For the converse suppose that the parameters correspond via the base
isomorphism, the first is regular, the characteristic is good, the outer
actions are compatible and the twist isomorphism is paired. Assume also
`CameralHaarStatement` for these data. Its criterion for each simultaneous
chart and each eligible morphism supplies `MatchesHaar`.
`balancedPicardCount_iff_of_cameral` then applies the index cancellation
for the two presentations. Thus the count relation using any one such
witness implies the stable orbital identity, proving the converse in
`cameralCountComparison_iff`. Neither the cameral measure criterion nor
the global argument for equality of the counts is proved here.
