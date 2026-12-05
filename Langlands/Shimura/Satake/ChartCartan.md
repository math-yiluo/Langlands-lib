# Cartan decomposition with dominant representatives for an unramified chart

Module `Langlands.Shimura.Satake.ChartCartan`, namespace
`Langlands.Shimura.KottwitzUnramified.Satake`.

## Main result

`exists_cartan`: let `c` be an unramified chart at a place `p` unramified in `K`
(`hp : IsUnramifiedAt p K`). Every point `g` of `G(ℚ_p)` can be written `g = k₁ λ(p) k₂` with
`k₁, k₂` in the level `c.level` and `λ` a dominant cocharacter (`dominant E K p n`, module
`Langlands.Shimura.Satake.ChartDominance`). Here `λ(p) = c.cocharPoint λ`.

## Source

Cartan decomposition `G = K Λ⁻ K` for the special maximal compact subgroup, as used in Cartier,
*Representations of p-adic groups: a survey*, Corvallis I (1979), §4.2 (printed p. 148), source
`cartier-1979-representations-padic-groups`.

## Proof

The section `Diagonal` repeats, with the same proofs, private lemmas of the Library module
`Langlands.Shimura.Unitary.UnramifiedChartHeckeProof`:

- `diagonal_at_conj`: if the coordinate of a point at `q` is diagonal, so is its coordinate at
  `q̄`, by the similitude equation.
- `reduce_fixed_place`: at a place with `q̄ = q`, two integral isometries supported at `q`
  (from `AntidiagonalCartan.antidiagonalCartan`) make the coordinate diagonal.
- `primeUnit_uniformizing` and `reduce_split_place`: at a split place, the Cartan decomposition
  of `GL_n` (`GeneralLinear.Cartan.exists_cartan`) and the lift of integral matrices to points of
  the level (`lift_split_level`) make the coordinate diagonal.
- `exists_diagonal_in_double_coset`: induction over conjugation-stable sets of places gives
  `a, b` in the level with `a g b` diagonal at every place.

The calculation uses `pointUnit_similitude` for the chart's similitude equation.

`exists_cartan` then proceeds as follows. The point `a g b` lies in the torus, so it equals
`λ(p) u` with `u ∈ T ∩ K_p` (`UnramifiedChart.exists_cocharHom_mul_level`).
`exists_smul_mem_dominant` gives a Weyl group element `s` with `s • λ` dominant. The Weyl
point `ṡ` of the level satisfies `λ(p) = ṡ⁻¹ (s • λ)(p) ṡ` (`weylPoint_conj_cocharPoint`).
Hence `g = (a⁻¹ ṡ⁻¹) (s • λ)(p) (ṡ u b⁻¹)`.
