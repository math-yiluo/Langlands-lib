# Reduction of the derived dimension comparison to structure theory

The module `Langlands.Endoscopy.Global.DerivedDimensionReduction` defines the proposition
`Langlands.Endoscopy.Global.Realization.DerivedDimensionReductionStatement`. It states the
reduction and does not prove it.

## The statement

`DerivedDimensionReductionStatement` is the implication: if

1. `Stabilization.StandardModel.MatrixMaximalTorusConjugacyStatement` (maximal tori of a
   Zariski-closed connected subgroup of `GL_n(ℂ)` are conjugate in it),
2. `GroupScheme.DerivedLieDimensionCorootStatement.{0, 0}` (the Lie algebra of the derived
   group of a connected reductive group has dimension the number of roots plus the rank of
   the lattice spanned by the coroots),
3. `Stabilization.StandardModel.SemisimpleCentralizerTorusCentralizerStatement` (a
   self-centralizing torus of the identity component of the centralizer of a semisimple
   element `s ∈ G` is self-centralizing in `G`),
4. `Stabilization.StandardModel.MatrixRootSubgroupGenerationStatement` (a subgroup of a
   connected reductive matrix group containing a self-centralizing torus and a root
   subgroup for every root is the whole group), and
5. `Stabilization.Elliptic.DualGroupQuasiSplitDeterminationStatement` (quasi-split groups
   with the same dual group and the same outer Galois action on it are isomorphic)

all hold, then `Realization.DerivedDimensionStatement (F := F)` holds for every number
field `F`. That statement, from the module `Langlands.Endoscopy.Global.AuxiliaryInduction`,
says: for every `S : Setting F`, datum `D : S.Datum`, realization `R : Realization D` and
component index `j` of `S.G`, the derived dimension of `R.group` is at most that of
`S.G.component j`, and if the two are equal then `S.twist.star.G ≅ R.group.G`.

## Mathematical background

The argument is the dimension count recalled in the page of
`Langlands.Endoscopy.Global.AuxiliaryInduction`, following Arthur's induction on
`dim G_der` in *A stable trace formula I*. The five hypotheses are the inputs from the
structure theory of reductive groups; the sources for 2–5 are on the pages of their
modules.

- Every component of the K-group `S.G` is an inner form of the quasi-split group
  `G* = S.twist.star.G`: a frame of the twist gives an isomorphism of the two groups over
  `F̄`, and the dimension of the Lie algebra of the derived group does not change under
  base change, so all components have the derived dimension of `G*`.
- By hypothesis 2 and the dual models `S.dualModel` and `R.dualModel`, the derived
  dimension of `G*` (resp. `G' = R.group.G`) is `|A| + rank ⟨A⟩`, where `A` (resp. `A'`) is
  the set of roots of the dual group `Ĝ` (resp. `Ĝ'`) with respect to an embedded maximal
  torus; the dual model identifies these roots with the coroots of the group.
- `Ĝ'` is the identity component of the centralizer in `Ĝ` of the semisimple element `s` of
  the endoscopic datum. By hypothesis 3 an embedded maximal torus of `Ĝ'` is
  self-centralizing in `Ĝ`; by hypothesis 1 it is conjugate in `Ĝ` to the embedded maximal
  torus of `Ĝ`, and the conjugation carries `A'` injectively into `A` by a lattice
  isomorphism. Hence `|A'| ≤ |A|` and `rank ⟨A'⟩ ≤ rank ⟨A⟩`, which is the inequality.
- In the case of equality, the conjugation carries `A'` onto `A`, so the conjugate of `Ĝ'`
  contains a root subgroup for every root of `Ĝ`; by hypothesis 4, `Ĝ' = Ĝ`. The splitting
  of the datum and the field `R.outer` show that the L-groups of `G*` and `G'` induce the
  same outer automorphisms of `Ĝ` over the dense image of `S.projection` in the Galois
  group, and hypothesis 5 gives `G* ≅ G'`.
