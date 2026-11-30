# Vertices of the building of `GL_2` and homothety classes of lattices

Module `Langlands.Geometry.Building.GeneralLinearTree.Assembly`, namespace
`Langlands.Geometry.Building.GeneralLinearTree`.

Let `F` be a nonarchimedean local field and
`D : KPBuildingDatum (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F))` building data of
`G = GL_2` satisfying the one-group axioms (`D.SatisfiesGroupAxioms`). This module identifies
the vertices of the reduced building of `D` with the homothety classes of `𝒪[F]`-lattices in
`F²` and the chamber-vertex graph with the graph of lattice classes (Kaletha–Prasad,
*Bruhat–Tits theory: a new approach*, Example 1.5.10, 15.1.23 and Proposition 15.1.31). It works from two inputs:

- a chart `T : TreeChart D` of the module `Langlands.Geometry.Building.GeneralLinearTree.Chart`
  (a coordinate `coord` on the apartment, vertices at integral coordinates, chambers between
  consecutive integers, and an element `g₀` computing the vertex parahorics);
- `I : LatticeTreeInput F`, a structure collecting facts about lattices in `F²`.

The two final theorems are the bodies of the propositions `GeneralLinearTwoTreeStatement` and
`GeneralLinearTwoLatticeClassStatement` of `Langlands.Geometry.Building.GeneralLinearTreeStatement`
for given `I`, `T` and `D.SatisfiesGroupAxioms`. These are supporting results; the module states
no target proposition and does not prove those two propositions themselves.

Notation: `𝔪 = IsLocalRing.maximalIdeal 𝒪[F]`, `ϖ = SplitTorusValuation.uniformizerUnit F`,
`δ = toMatrixGL (diagPow 1)` with matrix `diag(1, ϖ)` (`diagPow` and `integralK = GL_2(𝒪_F)` are
defined in `Chart`), and matrices act on lattices on column vectors as in
`Langlands.Geometry.Building.LatticeHomothetyClasses`.

## Lattice lemmas

- `glImage_injective`, `glImage_lt_glImage`: an invertible matrix acts injectively on
  `𝒪[F]`-submodules and preserves strict inclusions; `glImage_maximalIdeal_smul`:
  `g (𝔪 N) = 𝔪 (g N)` (`Submodule.map_smul''`).
- `smul_lt_of_lt`: `𝔪 L ⊊ L' ⊊ L` implies `𝔪 (gL) ⊊ gL' ⊊ gL`.
- `stabilizer_eq_of_homothetic`: homothetic lattices have the same stabilizer in `GL_2(F)`,
  since scalars commute with matrices (`glImage_smul`).
- `coe_toMatrixGL_diagPow_one`: the matrix of `δ` is `diag(1, ϖ)`.
- `maximalIdeal_smul_lt_glImage_diagPow_lt`: if `N` is the submodule of vectors with integral
  coordinates and `ϖ ∈ 𝒪[F]` is irreducible, then `𝔪 N ⊊ δ N ⊊ N`. Proof: `𝔪 = (ϖ)`
  (`IsDiscreteValuationRing.irreducible_iff_uniformizer`), so `𝔪 N = ϖ N`; `δ N` is the set of
  `(a, ϖ b)` with `a, b ∈ 𝒪[F]`; the vector `(1, 0)` lies in `δ N` but not in `ϖ N`, and `(0, 1)`
  lies in `N` but not in `δ N`, because `ϖ⁻¹ ∉ 𝒪[F]` (`ϖ` is not a unit).

## The lattice facts

`LatticeTreeInput F` has fields

- `std`, a lattice (the standard lattice `𝒪[F]²` in the intended instance);
- `exists_smul_std`: every lattice is `g · std` for some `g ∈ GL_2(F)`;
- `smul_std_eq_iff`: for `k ∈ G(F)`, `toMatrixGL k · std = std` iff `k ∈ integralK`;
- `mk_eq_of_stabilizer_eq`: lattices with the same stabilizer in `GL_2(F)` have the same class;
- `maximalIdeal_smul_std_lt`, `smul_std_lt`: `𝔪 std ⊊ δ std ⊊ std`;
- `exists_smul_std_pair`: if `𝔪 L ⊊ L' ⊊ L` then `L = g · std` and `L' = g δ · std` for one `g`;
- `graph`, a simple graph on `LatticeClass F (Fin 2)` with `graph_adj`: `X` and `Y` are adjacent
  iff `X = [L]`, `Y = [L']` with `𝔪 L ⊊ L' ⊊ L`; `isTree`: it is a tree; `encard_neighborSet`:
  each class has `q + 1` neighbours, `q = Nat.card 𝓀[F]`.

`LatticeTreeInput.comap_stabilizer_smul_std`: the stabilizer of `t · std`, pulled back along
`toMatrixGL`, is `t · integralK · t⁻¹` (from `smul_std_eq_iff`).

## Vertices and lattice classes

Fix `I` and `T`. `Vertex D` is the type `{y // D.base.IsVertex y}`.

- `chartLattice I T h n = (h g₀⁻¹ diag(1, ϖ^n)) · std`. By the chart, the parahoric of the vertex
  facet `{h · z}` with `coord z = n` is the stabilizer of this lattice pulled back to `G(F)`
  (`parahoric_eq_chartLattice`, `parahoric_vertexFacet_eq`).
- `graph_adj_chartLattice`: the classes of `chartLattice I T h n` and
  `chartLattice I T h (n + 1)` are adjacent, by `chartLattice_add_one` and `smul_lt_of_lt`
  applied to `𝔪 std ⊊ δ std ⊊ std`.
- `latticeClassOf I T v` is the class of `chartLattice I T h n` for a chosen presentation
  `v = h · z`, `coord z = n` (`exists_presentation`). `latticeClassOf_eq`: any presentation gives
  the same class. For both presentations, the representative lattice `chartLattice I T h n` has a
  stabilizer whose pullback along `toMatrixGL` is the parahoric of `{v}`
  (`parahoric_vertexFacet_eq`). The pullback is injective (`comap_toMatrixGL_injective`), so the
  two representative lattices have equal stabilizers in `GL_2(F)`, and lattices with equal
  stabilizers have equal homothety classes (`mk_eq_of_stabilizer_eq`). The relevant subgroup is
  the stabilizer of a representative lattice, not of its homothety class: the scalar matrix
  `ϖ I₂` fixes every class but sends `L` to the proper sublattice `ϖ L`.
- `latticeClassOf_smul`: if `w = g · v` then `latticeClassOf w = g · latticeClassOf v`
  (present `w` as `(g h) · z`).
- `parahoric_eq_stabilizer`: the parahoric of `{v}` is the pulled-back stabilizer of every
  lattice `L` in the class of `v` (`stabilizer_eq_of_homothetic`).
- `latticeClassOf_injective`: equal homothety classes give equal stabilizers of the
  representative lattices (`stabilizer_eq_of_homothetic`), hence equal vertex parahorics, hence
  equal vertices by `TreeChart.eq_of_parahoric_eq`. `latticeClassOf_surjective`: the class
  `[s · std]` is that of the vertex `chartVertex T (s' g₀) hz` with `coord z = 0`, where `s'`
  is the point of `G(F)` with matrix `s`. `latticeClassEquiv` is the resulting bijection
  `Vertex D ≃ LatticeClass F (Fin 2)`.
- `chamberVertexGraph_adj_iff`: `v`, `w` are adjacent in `chamberVertexGraph` iff their classes
  are adjacent in `I.graph`. Forward: a chamber has vertex set `{h · a, h · b}` with
  `coord a = n`, `coord b = n + 1` (`TreeChart.exists_buildingFacetVertices_eq_of_isChamber`),
  and the classes are adjacent by `graph_adj_chartLattice`. Backward: an adjacent pair is
  `([g · std], [g δ · std])` (`exists_smul_std_pair`); the vertices `(g' g₀) · a`, `(g' g₀) · b`
  with `coord a = 0`, `coord b = 1` span a chamber
  (`TreeChart.exists_isChamber_buildingFacetVertices_eq`) and have these classes, so by
  injectivity they are `v` and `w`.

## The two comparisons

- `treeStatement_of_input I T hD`: `latticeClassEquiv` and `chamberVertexGraph_adj_iff` give a
  graph isomorphism from the chamber-vertex graph to `I.graph`, so the former is a tree
  (`SimpleGraph.Iso.isTree_iff`). `Φ` maps the neighbour set of each vertex `v` of the
  chamber-vertex graph bijectively onto the neighbour set of `Φ v` in `I.graph`, so the former
  has as many elements as the latter, namely `q + 1` (`Set.InjOn.encard_image`,
  `I.encard_neighborSet`). A chamber has vertex set `{h · a, h · b}`
  with consecutive coordinates; these two vertices are distinct (the apartment map and the
  action are injective) and adjacent through the chamber itself.
- `latticeClassStatement_of_input I T hD`: `Φ = latticeClassEquiv`, with equivariance
  `latticeClassOf_smul`, adjacency `chamberVertexGraph_adj_iff` with `graph_adj`, and the
  parahoric `parahoric_eq_stabilizer`.
