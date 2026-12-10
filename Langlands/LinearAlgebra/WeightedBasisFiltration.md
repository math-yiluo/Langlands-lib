# Filtrations and block-diagonal parts for a basis with real weights

Module `Langlands.LinearAlgebra.WeightedBasisFiltration`, namespace
`Langlands.LinearAlgebra.WeightedBasis`.

Throughout, `K` is a field, `V` a `K`-vector space with a finite basis `b : Module.Basis ι K V`,
and `w : ι → ℝ` gives each basis vector a real weight. The module is elementary linear algebra,
proved directly; it is the first step of the big-cell argument used for
`Langlands.RealReductive.AdjointTorusCentralizerStatement` (see
`AdjointTorusCentralizerProof`). There, `b` is a basis of eigenvectors of `ad H` for a hyperbolic
element `H`, and `w` lists the eigenvalues.

## Coordinate subspaces and projections

- `supp b p`: the vectors whose `i`-th coordinate vanishes whenever `p i` fails, that is, the
  span of the `b i` with `p i`. `mem_supp` unfolds membership, `basis_mem_supp` and `supp_mono`
  are the obvious facts.
- `map_mem_of_basis`, `eq_of_basis`: a linear map sends `supp b p` into a submodule `S` (or two
  linear maps agree on `supp b p`) as soon as this holds on the basis vectors `b j` with `p j`.
  The proof expands `x = ∑ (b.repr x j) • b j`.
- `coordEnd b k`: the rank-one endomorphism `x ↦ (b.repr x k) • b k`.
- `proj b p = ∑ k with p k, coordEnd b k`: the projection onto `supp b p` along the other basis
  vectors. `repr_proj` computes its coordinates; `proj_basis`, `proj_mem_supp`, `proj_eq_self`,
  `proj_eq_zero`, `proj_add_proj_not`, `proj_mul_proj`, `proj_idem` and `proj_congr` follow.

## Weight filtrations

- `Fge b w c`, `Fgt b w c`, `Wt b w c`: the vectors of weight `≥ c`, `> c` and `= c`;
  `projEq b w c` is the projection onto `Wt b w c`.
- `IsUpper b w T`: `T (b j)` has weight `≥ w j` for every `j` (`T` does not lower weights).
  `isUpper_iff_blockTriangular` identifies this with Mathlib's `Matrix.BlockTriangular` for the
  matrix of `T` and the weights `OrderDual.toDual ∘ w`.
- `gr b w T = ∑ k, coordEnd b k * T * proj b (fun j => w j = w k)`: the block-diagonal part of
  `T`; `gr_basis` says that `gr b w T (b j)` is the weight-`w j` component of `T (b j)`.
- `gr_neg`: `gr` depends only on which weights are equal, so it is the same for `w` and `-w`.
  `isUpper_neg_iff`: `IsUpper b (-w) T` says that `T` does not raise weights.

## Results

- `gr_mem_wt`, `projEq_apply`: for `x` of weight `c`, `gr b w T x` has weight `c` and is the
  weight-`c` component of `T x`. `projEq_eq_zero`, `projEq_eq_self`: `projEq b w c` kills the
  vectors of weight `> c` and fixes those of weight `c`.
- `IsUpper.mapsTo_fge`, `IsUpper.mapsTo_fgt`: an upper endomorphism preserves `Fge b w c` and
  `Fgt b w c`. `IsUpper.sub_gr_mem`: for upper `T` and `x` of weight `c`, `T x - gr b w T x` has
  weight `> c`.
- `isUpper_one`, `IsUpper.mul`, `gr_one`, and `gr_mul`: `gr b w (S * T) = gr b w S * gr b w T`
  for upper `S`, `T`. Proof: for `x = b j`, write `T x = gr T x + r` with `r` of weight `> w j`;
  then the weight-`w j` component of `S (gr T x)` is `gr S (gr T x)`, and `S r` has weight
  `> w j`.
- `IsUpper.inv`: the inverse of an upper unit is upper (Mathlib's
  `Matrix.blockTriangular_inv_of_blockTriangular`, applied to the matrix of the unit).
- `IsUpper.det_gr`: an upper endomorphism and its block-diagonal part have the same
  determinant; both determinants are the product of the determinants of the same diagonal blocks
  (`Matrix.BlockTriangular.det`).
