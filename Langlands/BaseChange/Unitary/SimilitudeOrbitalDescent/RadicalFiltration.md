# The block-distance filtration of the parabolic radical

Let `C` be a similitude model over a field `F`, with matrix algebra `R = ∏_w M_n(B_w)`, and
`P` a standard Levi shape, whose blocks at the place `w` are those of `P.blocks w`. For a
coordinate `i` write `P.blockOf w i` for the index of its block. The submodule
`C.upperBlocks P k` of `R` consists of the matrices whose `(i, j)` entry vanishes unless
`blockOf w i + k + 1 ≤ blockOf w j`, that is, matrices supported at block distance more than
`k` above the diagonal. `C.layerBlocks P k` holds the matrices supported at block distance
exactly `k + 1`, and `C.skewLayer P k` the skew-adjoint ones among them.

This module filters the parabolic radical `N` of `P` by the subgroups `N_r` of similitudes `g`
with `g - 1 ∈ upperBlocks P r`, and attaches to `g ∈ N_r` its layer at distance `r + 1`. It is
the group-theoretic input for computing the Haar measure of `N` layer by layer, the standard
route to the descent of orbital integrals to the Levi [Labesse, Astérisque 257 (1999),
pp. 90–91].

## Products of block supports

- `mul_mem_blockSupport_of`: if `X` is supported on a block relation `T₁` and `Y` on `T₂`,
  and `T₁ a b ∧ T₂ b c` implies `T₃ a c`, then `X * Y` is supported on `T₃`; each entry
  `(X Y)_{ij} = Σ_l X_{il} Y_{lj}` is a sum of zero terms.
- `upperBlocks_mul_mem`: `upperBlocks P a · upperBlocks P b ⊆ upperBlocks P (a + b + 1)`.
- `upperBlocks_anti`: `upperBlocks P l ≤ upperBlocks P k` for `k ≤ l`.
- `adjoint_mem_upperBlocks`: the adjoint involution preserves `upperBlocks P k`. The adjoint
  entry at `(w, i, j)` is a conjugate of the entry of `X` at `(bar w, j.rev, i.rev)`, and
  reversing coordinates reverses the block order (`P.reverseBlocks`), so block distances are
  preserved.

## The layer projection

- `layerPart k : R →ₗ[F] R` keeps the entries at block distance exactly `k + 1` and sets the
  others to zero (`layerPart_apply`). Its image lies in `layerBlocks P k` (`layerPart_mem`), it
  is the identity there (`layerPart_of_mem`), and it vanishes on `upperBlocks P (k + 1)`
  (`layerPart_eq_zero`).
- `layerCond_bar_rev_iff`: the distance condition at `(bar w, i.rev, j.rev)` with the roles of
  the coordinates exchanged is the condition at `(w, j, i)`.
- `layerPart_adjoint`: the layer projection commutes with the adjoint involution.
- `layerPart_conjLinear`: for a unit `g` of `R` with `g` and `g⁻¹` block-diagonal, the layer
  projection commutes with `X ↦ g X g⁻¹`. The proof splits `X` into its layer part and the
  rest; conjugation by a block-diagonal unit preserves both supports
  (`conjLinear_mem_blockSupport`).

## The filtration subgroups

- `radicalFiltration r`: the preimage, under the map sending a similitude to its family of
  matrix components, of the product over `w` of the subgroups
  `RadicalDistance.distanceSubgroup (P.blocks w) r` of unipotent block-upper-triangular
  matrices `u` with `u - 1` supported at block distance more than `r`.
- `mem_radicalFiltration_iff`: `g ∈ radicalFiltration P r` if and only if
  `g - 1 ∈ upperBlocks P r`, where `g` stands for its matrix component.
- `radicalFiltration_zero`: the subgroup for `r = 0` is the parabolic radical.
- `radicalFiltration_anti` and `radicalFiltration_le_parabolicRadical`: the subgroups
  decrease and lie in the parabolic radical.
- `conj_mem_radicalFiltration` and `mem_normalizer_radicalFiltration`: every element `x` of
  the standard Levi normalizes each step, since `x g x⁻¹ - 1 = x (g - 1) x⁻¹` and the matrix
  component of `x` is block-diagonal.

## The layer vector

- `layerVector r g = layerPart r (g - 1)`, the entries of `g - 1` at block distance exactly
  `r + 1`.
- `layerVector_mul`: on `radicalFiltration P r` the layer vector is additive. Indeed
  `gh - 1 = (g - 1) + (h - 1) + (g - 1)(h - 1)` and the product term lies in
  `upperBlocks P (2r + 1) ≤ upperBlocks P (r + 1)`.
- `layerVector_eq_zero_iff`: for `g ∈ radicalFiltration P r`, the layer vector vanishes if
  and only if `g ∈ radicalFiltration P (r + 1)`.
- `layerVector_conj`: for `x` in the standard Levi, the layer vector of `x g x⁻¹` is
  `x · layerVector r g · x⁻¹` (by `layerPart_conjLinear`).

## Consequences of the multiplier being one

These results assume that `F` is a Hausdorff topological ring and `n ≠ 0`, the hypotheses
under which the parabolic radical is described through the Levi projection.

- `multiplier_eq_one_of_mem_parabolicRadical`: an element of the parabolic radical has
  similitude multiplier `1`, since the Levi projection preserves the multiplier and sends the
  radical to `1`.
- `radicalFiltration_eq_bot`: `radicalFiltration P n` is trivial. Block distances are less
  than `n`, so `upperBlocks P n = 0`; the matrix component is then `1` and the multiplier is
  `1`.
- `layerVector_mem_skewLayer`: the layer vector of `g ∈ radicalFiltration P r` lies in
  `skewLayer P r`. With `X = g - 1`, the relation `g · adjoint g = 1` reads
  `X + adjoint X + X · adjoint X = 0`. The product lies in `upperBlocks P (2r + 1)`, so
  applying `layerPart r`, which commutes with the adjoint, gives
  `layerPart r X + adjoint (layerPart r X) = 0`.
