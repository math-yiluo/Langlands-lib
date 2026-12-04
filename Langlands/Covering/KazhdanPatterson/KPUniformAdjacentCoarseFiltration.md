# The coarse Jacquet filtration at an adjacent merge of equal blocks

Let `σ` be a central cover of `GL_{md}(F)` by `μ_n(F)` over a nonarchimedean
local field `F` with `n` nonzero in `F`, carrying the topology of an open local
splitting. Let `M̃_I` be the covered standard Levi of the uniform shape with `m`
blocks of size `d`, and let `M̃_J` be the covered standard Levi obtained by
merging the blocks `k` and `k + 1`. For a cuspidal representation `A` of `M̃_I`
(`IsKPStandardCuspidal`), consider the normalized Jacquet module along `M̃_J` of
the normalized induction of `A` to the whole cover.

`kpUniformAdjacentMergeFiltration` gives a finite filtration of this Jacquet
module whose grades are relative normalized inductions, from `M̃_I` to `M̃_J`,
of the conjugates of `A` by the canonical lifts `kpUniformPermutationLift` of
block permutations `ε i`. The permutations `ε i` are pairwise distinct and
satisfy `ε i k < ε i (k + 1)`, so each lists the two merged source labels in
increasing order.

The proof applies the cuspidal geometric lemma `kpLeviCuspidalGeometricGrades`
with the inducing Levi `M̃_I` and the target `M̃_J`, deletes the zero grades with
`ObjectRepFiltration.zeroFactorDeletionTheorem`, and identifies each surviving
Weyl representative with a block permutation by
`uniform_adjacentMerge_surviving_word`: a minimal representative for the pair of
shapes conjugating the uniform shape into the merged shape is the block
permutation of a word increasing at `k`. Injectivity of the words follows from
injectivity of the representatives in the geometric lemma. This is the
covered version of the geometric lemma of Bernstein and Zelevinsky (§2.12) in
the form of Kaplan, Lapid and Zou, Proposition 5.7, specialized to a uniform
cuspidal inducing datum.
