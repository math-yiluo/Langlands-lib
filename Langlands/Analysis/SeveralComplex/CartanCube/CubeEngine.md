# Cartan's Theorems A' and B near closed cubes

Module `Langlands.Analysis.SeveralComplex.CartanCube.CubeEngine`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

The slab definitions and lemmas (including their inclusions in box thickenings) apply to any
coordinate type `σ`. The dimension `Q.dim`, the slab families `Q.reSlabFamily j`,
`Q.imSlabFamily j` and `cube_engine` are for a finite coordinate type `σ` (`[Fintype σ]`). The two
point lemmas `hasGens_singleton` and `hasSyz_singleton` hold for any topological space with a
`HolStructure`.

For a coherent sheaf over an open set of `σ → ℂ` and a closed cube in that set, finitely many
sections near the cube generate the sheaf near the cube (Theorem A'), and every section near the
cube is a combination of any given generators near the cube (Theorem B in degree one). This is
Cartan's theorem on closed cubes, which Cartan proves by induction on the real dimension
(H. Cartan, Séminaire Cartan 1951/52, exposé XIX, §2, pp. 19-5–19-8; Gunning–Rossi, *Analytic
functions of several complex variables*, §VI.E–F, follow a related route via matrix splitting
and amalgamation of syzygies). It is established here, by the same induction, for the
sheaf-theoretic framework of module `HolSheaf`, with Oka's coherence theorem as a hypothesis.

## Results

- `Q.reSlab j u v`, `Q.imSlab j u v`: the cube obtained from `Q` by replacing the interval of
  `re z_j`, resp. `im z_j`, by `[u, max u v]` (`mem_toSet_reSlab`, `mem_toSet_imSlab`). It is a
  part of `Q` (a slab) when `[u, max u v]` lies within the original interval of that
  coordinate; otherwise it may leave `Q` (for a real factor `[0, 1]`, `u = v = 2` gives a
  nonempty slice outside `Q`). The full slab is `Q`
  (`toSet_reSlab_lo_hi`, `toSet_imSlab_lo_hi`); adjacent slabs have union the combined slab
  (`reSlab_union`, `imSlab_union`) and intersection the common slice (`reSlab_inter`,
  `imSlab_inter`); adjacent slabs are the two halves of a cut of a slab
  (`toSet_cutLeft_reSlab`, `toSet_cutRight_reSlab`, `toSet_cutLow_imSlab`,
  `toSet_cutHigh_imSlab`); slabs near a slice lie in its box thickening (`reSlab_subset_thick`,
  `imSlab_subset_thick`).
- `Q.dim`: the number of coordinates whose rectangle has positive width plus the number whose
  rectangle has positive height. A slice in a non-degenerate direction has smaller dimension
  (`dim_reSlab_lt`, `dim_imSlab_lt`); a cube of dimension zero is a point
  (`toSet_eq_singleton`); a cube of positive dimension has a non-degenerate direction
  (`exists_wide`).
- `Q.reSlabFamily j : SlabFamily (σ → ℂ) (Q.lo j).re (Q.hi j).re` and
  `Q.imSlabFamily j : SlabFamily (σ → ℂ) (Q.lo j).im (Q.hi j).im`: the slabs of `Q` in one real
  direction form slab families (module `SlabEngine`).
- `hasGens_singleton`, `hasSyz_singleton` (for any topological space `X` with a `HolStructure`
  and any `F : CSheaf 𝒪`): Theorem A' at a point `p ∈ Y` when `F` is locally finitely generated
  over `Y` (`hasGens_singleton`), and Theorem B at any point `p`, which follows directly from the
  definition of a generating family (`hasSyz_singleton`).
- `cube_engine` (**Cartan's Theorems A' and B near closed cubes**). Assume
  `OkaProperty (stdHol (σ → ℂ))`. For every `n`, every open `Y ⊆ σ → ℂ`, every
  `F : CSheaf (stdHol (σ → ℂ))` coherent over `Y` and every cube `Q` with `Q.dim ≤ n` and
  `Q.toSet ⊆ Y`, `HasGens F Q.toSet` and `HasSyz F Q.toSet` hold.

## Proofs

`cube_engine` is proved by induction on `n`. A cube of dimension zero is a point, where
`HasGens` is local finite generation and `HasSyz` is the definition of generation. A cube of
positive dimension has a non-degenerate real direction (`exists_wide`); its slabs in that
direction form a slab family whose slices have smaller dimension, so the induction hypothesis
applies to the slices and `SlabFamily.engine` gives the statements for the whole cube. The slab
family axioms come from module `AnalyticCut`: adjacent slabs are the halves of a real
(`cousinPair_cut`, `splitPair_cut`) or imaginary (`cousinPair_cutIm`, `splitPair_cutIm`) cut of
a cube, and the `tube` axiom follows from `exists_thick_subset` and `reSlab_subset_thick`,
`imSlab_subset_thick`.
