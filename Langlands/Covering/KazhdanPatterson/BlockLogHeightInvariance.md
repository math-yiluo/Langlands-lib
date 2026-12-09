# Invariance of the block logarithmic height

Module `Langlands.Covering.KazhdanPatterson.BlockLogHeightInvariance`, namespace
`Langlands.KazhdanPatterson`.

## Setting

`K` is a number field and `P : BlockShape r` a block shape with blocks `j : Fin P.length` of sizes
`P.size j`; `P.index j i` is the position in `Fin r` of the `i`-th coordinate of block `j`. For
`g ∈ GL_r(𝔸_K)` with Iwasawa decomposition `g = β κ` (`β` upper triangular, `κ` in the standard
maximal compact subgroup), `PrimitiveAdelicHeight.iwasawaNorm K r i g` is the idele norm of the
diagonal entry `i` of `β`; it does not depend on the decomposition (module
`Langlands.Global.AdelicGLIwasawaWeights`). The block logarithmic height
`blockLogHeight P g : Fin P.length → ℝ` (module
`Langlands.Covering.KazhdanPatterson.KPBlockConstantTermCuspidalStepInputs`) has component `j`
equal to `∑ i, log (iwasawaNorm K r (P.index j i) g)`, the logarithm of `|det β_j|`, where `β_j`
is the diagonal block `j` of `β`. It is the map `H_P = log_M ∘ m_P` of Mœglin–Waldspurger
(*Spectral decomposition and Eisenstein series*, 1995, I.1.4, printed pp. 5–7: the absolute
values `|χ|` of rational characters, the logarithm `log_M` of equation (4), and the Iwasawa
projection `m_P`) for the standard parabolic subgroup of shape `P`, written in the coordinates
given by the determinant characters of the blocks: `H_P(g)` is determined by the absolute values
of the determinants of the diagonal blocks of the `P`-part of an Iwasawa decomposition of `g`.

## Definitions

- `blockIwasawaNorm P j g`: the product over the positions `i` of block `j` of
  `iwasawaNorm K r (P.index j i) g`.

## Results

- `blockShape_index_strictMono`: the positions of a block are numbered increasingly.
- `blockLogHeight_apply_eq_log`: component `j` of `blockLogHeight P g` is
  `log (blockIwasawaNorm P j g)` (logarithm of a product of positive numbers).
- `determinantNorm_leviProjection_upperTriangular`: for upper triangular `β`, the determinant norm
  of the diagonal block `j` of `β` is the product of the idele norms of the diagonal entries at the
  positions of block `j` (the diagonal block is upper triangular, since the positions increase).
- `blockIwasawaNorm_borel_mul_compact`: hence `blockIwasawaNorm P j (β κ)` is the determinant norm
  of the diagonal block `j` of `β` (`iwasawaNorm_borel_mul_compact`).
- `determinantNorm_leviProjection_of_mem_standardCompact`: the diagonal blocks of an element of
  `P(𝔸_K)` in the standard maximal compact subgroup have determinant norm `1`; they lie in the
  standard maximal compact subgroup of the block (`leviProjection_mem_standardCompact`), whose
  image under the continuous character `determinantNorm` is a compact subgroup of `ℝ_{>0}`, hence
  trivial.
- `determinantNorm_leviProjection_rational`: the diagonal blocks of a rational point of `P` have
  determinant norm `1`, by the product formula (`determinantNorm_rational`).
- `blockIwasawaNorm_rational_mul`, `blockLogHeight_rational_mul`: for `γ ∈ P(K)`,
  `blockLogHeight P (γ g) = blockLogHeight P g`. Proof: write `g = β κ` and `γ β = β' κ'`
  (Iwasawa decompositions). Then `γ g = β' (κ' κ)`, and `κ' = β'⁻¹ γ β` lies in `P(𝔸_K)`. Since
  `g ↦ |det g_j|` on `P(𝔸_K)` is multiplicative in the diagonal blocks,
  `|det β'_j| = |det γ_j| · |det β_j| · |det κ'_j|⁻¹ = |det β_j|` by the two previous results.
- `blockLogHeight_mul_of_unitriangular`: left multiplication by an upper triangular adelic matrix
  `u` with diagonal entries `1` does not change `blockLogHeight P`, since
  `iwasawaNorm (u g) = |u_ii| · iwasawaNorm g` (`iwasawaNorm_mul_left`).
- `continuous_blockLogHeight`: `blockLogHeight P` is continuous, as a finite sum of logarithms of
  the continuous positive functions `iwasawaNorm` (`continuous_iwasawaNorm`).

## Use

In `Langlands.Covering.KazhdanPatterson.KPConstantTermTestCuspidal` these facts show that the
cutoff factor `b (blockLogHeight P (p e))` of `kpConstantTermTest` is continuous, left invariant
under the lifts of `P(K)`, and left invariant under the lifts of all block unipotent radicals
(whose images are upper unitriangular).
