# The induction step of Cartan's theorems along a family of slabs

Module `Langlands.Analysis.SeveralComplex.CartanCube.SlabEngine`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

`E` is a complex normed space. A slab family abstracts the slabs `{u ≤ φ ≤ v}` of a cube for one
real coordinate `φ`; the theorem `SlabFamily.engine` passes Cartan's Theorems A' and B
(`HasGens`, `HasSyz`, module `EngineDefs`) from the slices of the family to the whole family.

## Definitions

- `SlabFamily E a b`: sets `K u v ⊆ E` for real `u, v` such that, for `a ≤ u ≤ v ≤ w ≤ b`,
  `K u v ∪ K v w = K u w` (`union`), `K u v ∩ K v w = K v v` (`inter`), `CousinPair (K u v) (K v w)`
  (`cousin`) and `SplitPair (K u v) (K v w)` (`split`); and (`tube`) for every `t ∈ [a, b]` and
  every open `U ⊇ K t t` there is `δ > 0` with `K u v ⊆ U` whenever `a ≤ u ≤ v ≤ b`,
  `t - δ < u` and `v < t + δ`.

## Results

- `HasSyz.of_le`: to prove `HasSyz F K` it suffices to consider neighbourhoods of `K` inside a
  fixed open set `Y ⊇ K`.
- `SlabFamily.subset`: `K u v ⊆ K a b` for `a ≤ u ≤ v ≤ b`.
- `SlabFamily.hasGens`: for `F : CSheaf (stdHol E)`, if `HasGens F (K t t)` and
  `HasSyz F (K t t)` hold for all `t ∈ [a, b]`, then `HasGens F (K u w)` for all
  `a ≤ u ≤ w ≤ b`.
- `SlabFamily.inSpan`: let `a ≤ b`, `ν : Fin m → F.M U` generate `F` over `U ⊇ K a b` and
  `s : F.M U`. If `HasSyz F (K t t)`, `HasGens (rel F ν) (K t t)` and `HasSyz (rel F ν) (K t t)`
  hold for all `t ∈ [a, b]`, then `InSpan F ν s (K a b)`.
- `SlabFamily.engine` (**induction step**). Assume `OkaProperty (stdHol E)` and `a ≤ b`. If for
  every open `Y ⊇ K a b` and every sheaf `G` coherent over `Y`, `HasGens G (K t t)` and
  `HasSyz G (K t t)` hold for all `t ∈ [a, b]`, then every `F` coherent over an open
  `Y ⊇ K a b` satisfies `HasGens F (K a b)` and `HasSyz F (K a b)`.

## Proofs

Both `SlabFamily.hasGens` and `SlabFamily.inSpan` are proved by `interval_induction`. Locally,
near a slice `K t t`, the statement for the thin slabs `K u v` follows from the statement near
the slice and the `tube` axiom. Gluing two adjacent slabs uses `hasGens_union` for generators
(with `HasSyz` near the common slice) and `inSpan_union` for combinations (with Theorem A' and B
for the relation sheaf `rel F ν`). In `SlabFamily.engine` Theorem B for `F` is reduced by
`HasSyz.of_le` to neighbourhoods `U ⊆ Y`; there the relation sheaf of a generating family over
`U` is coherent over `U` (`coherent_rel`, which uses Oka's property), so the hypothesis applies
to it.
