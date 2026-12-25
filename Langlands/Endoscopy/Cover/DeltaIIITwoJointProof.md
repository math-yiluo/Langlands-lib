# The comparison of χ-data embeddings on the inputs of Δ_III₂

`Langlands.Endoscopy.Cover.deltaIIITwoJointStatement` proves
[`DeltaIIITwoJointStatement`](QuasiSplitComparison.md).

## The statement

The data are over a finite extension `E` of `F` in the form of the comparison
[`ChiComparisonLaw`](ChiDataComparison.md): the Weil group `W` acts through a continuous
`q : W → Gal(E/F)`, the χ-data on `W` are `weilChi q art χ`, `w ↦ χ(α, art(w))`, and the
L-groups `ᴸG` and `𝓗` (the latter as the matrix L-group `EndoscopicDatum.toMatrixLGroup`)
share the dual torus embedding `j`. Let `ChiComparisonLaw` hold on the `G` side and on the
`H` side, let `χ` be χ-data, continuous on the fields of definition, for the roots of `G` and
for those of `H`, and let `a : W → T̂` be a cocycle of Langlands–Shelstad, *On the definition
of transfer factors* (1987), §3.5, in the form `IsDeltaIIITwoCocycle`. Then there are matrix
parts `c_G`, `c_H` with `c_H(w) = j(a(w)) c_G(w)` for all `w`, genuine characters `θ_G`,
`θ_H`, Weil choices `A_G`, `A_H` and torus L-homomorphisms `ξ_G`, `ξ_H` such that `ξ_G` is a
twist of the canonical embedding for `G` by `θ_G` (`IsChiTwist`) with matrix part `c_G` on the
Weil section (`HasWeilMatrix`), and likewise for `H`. The twist by a genuine character is that
of Kaletha, *On L-embeddings and double covers of tori over local fields*, Definition 3.4.5,
and its comparison with χ-data embeddings is the map (4.1.1) there, which `ChiComparisonLaw`
expresses.

## The proof

`ChiComparisonLaw.exists_chiTwist_of_isChiEmbedding` reads one direction of
`ChiComparisonLaw` for a single good `χ`. The law gives a genuine character `θ` with the
χ-data normalization of `χ` (`HasChiCharacter`, from the existence part of its unique
existence clause). For that `θ`, the third clause of the law takes every matrix part `c` of a
χ-data embedding with χ-data `weilChi q art χ` (`IsChiEmbedding`, the embeddings
`classicalMap χ` of the law) to a Weil choice `A` and a twist `ξ` of the canonical embedding by
`θ` with `HasWeilMatrix q L j ξ c`.

`deltaIIITwoJointStatement` unfolds the cocycle condition `IsDeltaIIITwoCocycle`: besides
the two splitting conditions, which the proof does not use, it provides matrix parts `c_G`,
`c_H` of χ-data embeddings into `L.group` and into `Dat.group`, with the same χ-data
`weilChi q art χ` and the same `j`, satisfying `c_H(w) = j(a(w)) c_G(w)`. The groups
`L.toMatrixLGroup.group` and `(Dat.toMatrixLGroup hconn).group` are by definition `L.group`
and `Dat.group`, so `c_G` and `c_H` are witnesses for the embeddings `classicalMap χ` of the
two laws. Applying `ChiComparisonLaw.exists_chiTwist_of_isChiEmbedding` on each side gives
`θ_G`, `A_G`, `ξ_G` and `θ_H`, `A_H`, `ξ_H`; the relation between `c_G` and `c_H` is the one
of the cocycle.
