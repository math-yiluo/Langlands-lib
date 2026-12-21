# The Jacquet cells of the two orderings of two blocks

Let `B₀ = Shahidi.twoBlocks (m+1) (n+1)` be Shahidi's two-block shape of `GL_(m+n+2)` and let
`τ` be the transposition of the two blocks, so that `permutedShape B₀ τ` is the shape
`(n+1, m+1)`. This module relates the Jacquet cells of the `BlockModels` construction for
both shapes to Shahidi's coordinates `u'(X)`, `u(X)` and to his permutation `w_(m,n)`
(`Shahidi.blockWeyl`).

## Coordinates of the cells

- `twoBlocks_reverse_index_zero`, `twoBlocks_reverse_index_one` and their analogues
  `permutedTwoBlocks_reverse_index_zero`, `permutedTwoBlocks_reverse_index_one` compute the
  coordinate indices of the reversed shapes `(n+1, m+1)` and `(m+1, n+1)`.
- `reverseCoordinates g` is the upper-right `(n+1) × (m+1)` block of `g`. By
  `eq_intertwiningUnipotent_of_mem_reverse`, an element `g` of the unipotent radical of the
  reversed shape `B₀.reverse` (the domain of the Jacquet cell of `B₀`) is
  `Shahidi.intertwiningUnipotent (m+1) (n+1) (reverseCoordinates g)`, that is, Shahidi's `u'(X)`.
- `upperCoordinates g` is the upper-right `(m+1) × (n+1)` block of `g`. By
  `eq_upper_of_mem_permuted_reverse`, an element of the unipotent radical of the reversed
  exchanged shape is `Shahidi.upper (m+1) (n+1) (upperCoordinates g)`, Shahidi's `u(X)`.

## Longest representatives and `w_(m,n)`

- `coordinatePerm_permutedShape_swap`: for any block shape, the coordinate permutation of the
  exchange of blocks `i`, `j` taken from the exchanged shape is the inverse of the one taken
  from the original shape.
- `revPerm_two`: the order reversal of `Fin 2` is the transposition.
- `long_twoBlocks`, `long_permutedTwoBlocks`: the longest representative `BlockModels.long` of
  either shape is the Weyl representative `weylRepresentative` of the transposition.
- `permutation_permutedTwoBlocks_swap_inv`: the permutation matrix of the exchange taken from
  the exchanged shape has inverse `w_(m,n)⁻¹`.
- `inducedEval_long_inv_mul`: for blocks `π` of `B₀` with central characters `ω₀`, `ω₁` and a
  vector `f` of the induced model at `s`,
  `f(long⁻¹ x) = ω₀(-1)^(n+1) · f(w_(m,n) x)`.
- `inducedEval_long_inv_mul_permuted`: for a vector `f` of the induced model of the exchanged
  shape with blocks `τ π`, `f(long⁻¹ x) = ω₁(-1)^(m+1) · f(w_(m,n)⁻¹ x)`.

Both evaluation formulas rewrite `long` as the Weyl representative of the adjacent exchange.
The Library's `inducedEval_adjacentLift_inv_mul` evaluates an induced vector after the inverse
of that signed permutation matrix. Its signs, read through the central characters, are
computed by `prod_adjacentLiftSigns`. The remaining permutation matrix is `w_(m,n)`
(`permutation_twoBlocks_swap_inv`), respectively `w_(m,n)⁻¹`
(`permutation_permutedTwoBlocks_swap_inv`).
