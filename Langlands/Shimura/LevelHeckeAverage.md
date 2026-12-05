# Compact averages of translates of fixed vectors

The module `Langlands.Shimura.LevelHeckeAverage` (namespace `Langlands.Shimura.LevelHecke`)
expresses the average over a compact open level `K` of a translate `ρ(g) v` of a `K`-fixed
vector `v` through the double coset `K g K`.

## Setting

`k` is a field of characteristic zero, `G` a topological group, `ρ` a smooth representation of
`G` over `k` (the Library's `IsSmooth`), and `K : CompactOpenLevel G` a compact open subgroup.
`averageMap ρ hρ K.openSubgroup K.isCompact` (module
`Langlands.Representation.Compact.CharZeroAverage`) is the projection onto the `K`-fixed
vectors that averages a vector over its finite `K`-orbit. The module `LevelHecke` defines
`HeckeCosets K K g`, the finite set of left cosets of `K ∩ g K g⁻¹` in `K`, and the
double-coset operator `heckeOperator ρ K K g`, which sends a `K`-fixed vector `v` to
`∑_{a ∈ K/(K ∩ g K g⁻¹)} ρ(a g) v`. The module `LevelHeckeAlgebra` defines the element
`doubleCoset K g` of the Hecke algebra `LevelHeckeAlgebra k K.subgroup`, the indicator of the
cosets in `K g K`, which acts on `K`-fixed vectors by `heckeOperator ρ K K g`
(`doubleCoset_smul`).

## Results

- `averageMap_apply_eq_heckeOperator`: for a `K`-fixed vector `v`,
  `averageMap (ρ(g) v) = |K/(K ∩ g K g⁻¹)|⁻¹ • heckeOperator ρ K K g v`.
- `averageMap_apply_eq_doubleCoset_smul`: the same with the right side written as
  `|K/(K ∩ g K g⁻¹)|⁻¹ • (doubleCoset K g • v)`.

## Proof

The identity `inv_card_smul_doubleCoset_apply` in `LevelHeckeIrreducible` computes the fixed projection of the translate in the space of `K`-fixed vectors. Applying the inclusion into `V` gives the compact average. The scalar action on fixed vectors and `doubleCoset_smul` express the result through the double-coset operator.

## Use

For a vector `v` that is an eigenvector of the Hecke algebra with character `ω`, the average of
`ρ(g) v` is `|K/(K ∩ g K g⁻¹)|⁻¹ ω(doubleCoset K g) • v`: the averages of the translates of `v`
are determined by `ω` alone. This is the formula, with `K`-averages in place of Haar integrals,
by which Cartier expresses the spherical function of a spherical representation through its
Hecke character (Cartier, *Representations of p-adic groups: a survey*, Corvallis Part I
(1979), §4.3, formula (30), printed p. 149, source `cartier-1979-representations-padic-groups`).
