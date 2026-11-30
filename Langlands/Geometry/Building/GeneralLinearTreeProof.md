# Proof of the tree regression for `GL_2`

Module `Langlands.Geometry.Building.GeneralLinearTreeProof`, namespace
`Langlands.Geometry.Building`.

This module proves the two propositions of
[`GeneralLinearTreeStatement`](GeneralLinearTreeStatement.md), at an arbitrary universe `u`:

- `generalLinearTwoTree : GeneralLinearTwoTreeStatement.{u}`: for a nonarchimedean local field
  `F` and building data `D` of `G = GL_2` over `F` with `D.SatisfiesGroupAxioms`, the
  chamber-vertex graph of the reduced building is a tree, every vertex has `q + 1` neighbours
  (`q = Nat.card 𝓀[F]`), and every chamber is incident to exactly two vertices, which are
  adjacent;
- `generalLinearTwoLatticeClass : GeneralLinearTwoLatticeClassStatement.{u}`: there is a
  `G(F)`-equivariant bijection `Φ` from the vertices to the homothety classes of
  `𝒪[F]`-lattices in `F²`, under which adjacency is `𝔪 L ⊊ L' ⊊ L` on representatives, and the
  parahoric of the facet of a vertex `v` is the stabilizer of every lattice `L` with
  `Φ v = [L]`.

These are Kaletha–Prasad, *Bruhat–Tits theory: a new approach*, Example 1.5.10, 15.1.23 and
Proposition 15.1.31. No premise beyond
`D.SatisfiesGroupAxioms` is used.

## The proof

The proof combines three modules.

1. **Lattices** (`Langlands.Geometry.Building.LatticeTree`). With `std = 𝒪[F]²`
   (`LatticeTree.stdLattice F`), it proves that `GL_2(F)` is transitive on lattices
   (`exists_smul_stdLattice`), that the stabilizer of `std` is the image of `GL_2(𝒪[F])`
   (`smul_stdLattice_eq_iff`), that two lattices have the same homothety class exactly when
   they have the same stabilizer in `GL_2(F)` (`mk_eq_mk_iff_stabilizer_eq`), that every pair
   `𝔪 L ⊊ L' ⊊ L` is a translate of
   `(std, δ std)` with `δ = diag(1, ϖ)` (`exists_smul_eq_of_lt`), and that the graph
   `latticeGraph F` on lattice classes, with adjacency `𝔪 L ⊊ L' ⊊ L`, is a tree
   (`latticeGraph_isTree`) with `q + 1` neighbours at every class (`encard_neighborSet`).
2. **The chart** (`Langlands.Geometry.Building.GeneralLinearTree.Chart`).
   `GeneralLinearTree.nonempty_treeChart D hD` gives a coordinate `coord` on the apartment of
   `D` with vertices at integral coordinates, chambers between consecutive integers, and an
   element `g₀` such that the parahoric of the vertex facet `{h · z}` with `coord z = n` is
   `GL_2(𝒪[F])` conjugated by `h g₀⁻¹ diag(1, ϖ^n)`.
3. **The comparison** (`Langlands.Geometry.Building.GeneralLinearTree.Assembly`). For a
   structure `I : GeneralLinearTree.LatticeTreeInput F` of lattice facts and a chart `T`,
   `GeneralLinearTree.treeStatement_of_input I T hD` and
   `GeneralLinearTree.latticeClassStatement_of_input I T hD` are the bodies of the two
   propositions. The bijection sends the vertex `h · z` with `coord z = n` to the class of
   `h g₀⁻¹ diag(1, ϖ^n) · std`.

This module defines `GeneralLinearTree.latticeTreeInput F : LatticeTreeInput F` from the
results of `LatticeTree`:

- `std`, `exists_smul_std`, `mk_eq_of_stabilizer_eq`, `exists_smul_std_pair`, `graph`,
  `graph_adj`, `isTree`, `encard_neighborSet` are the corresponding results of `LatticeTree`,
  with the uniformizer `LatticeTree.uniformizerInt F`, whose image in `F` is
  `SplitTorusValuation.uniformizerUnit F` (`uniformizerInt_coe_eq`); the matrix of
  `diagPow 1` is `diag(1, ϖ)` by `GeneralLinearTree.coe_toMatrixGL_diagPow_one`;
- `smul_std_eq_iff` combines `LatticeTree.smul_stdLattice_eq_iff` with
  `mem_integralPoints_iff`, which describes `GL_2(𝒪[F])` inside `G(F)` as the points whose
  matrix lies in the image of `Matrix.GeneralLinearGroup.map (algebraMap 𝒪[F] F)`;
- `maximalIdeal_smul_std_lt` and `smul_std_lt` (`𝔪 std ⊊ δ std ⊊ std`) are
  `GeneralLinearTree.maximalIdeal_smul_lt_glImage_diagPow_lt`, applied to the description of
  `std` as the vectors with integral coordinates (`LatticeTree.mem_stdLattice`).

Each theorem introduces `F` and `D`, obtains a chart `T` from `nonempty_treeChart D hD`, and
applies the corresponding `…_of_input` theorem to `latticeTreeInput F` and `T`.
