# Block-diagonal parts of Lie algebra automorphisms

Module `Langlands.LinearAlgebra.WeightedBasisLie`, namespace
`Langlands.LinearAlgebra.WeightedBasis`.

Let `L` be a Lie algebra over a field `K` with a finite basis `b` and real weights `w` (see
[WeightedBasisFiltration](WeightedBasisFiltration.md)). The bracket is **graded**
(`IsGradedBracket b w`) if `⁅b i, b j⁆` has weight `w i + w j` for all `i`, `j`; this holds when
`b` is an eigenbasis of `ad H` and `w` lists the eigenvalues. The module shows that the
block-diagonal part of the upper factor of an automorphism is again an automorphism, with the
same fixed vectors of a given weight and the same commuting weight-preserving endomorphisms. The
argument compares weight components and is proved directly.

## Statements

- `lie_mem_of_basis`: the bracket of `supp b p` and `supp b q` lies in a submodule `S` as soon as
  the brackets of the corresponding basis vectors do.
- `IsGradedBracket.neg`: a bracket graded by `w` is graded by `-w`.
  `IsGradedBracket.lie_mem_fgt_left`, `lie_mem_fgt_right`, `lie_mem_wt`: brackets of vectors of
  weights `> α` and `≥ β` (and so on) have weight `> α + β`; brackets of vectors of weights `α`,
  `β` have weight `α + β`.
- `projEq_lie` (**weight components of a twisted bracket**): for upper `T`, `S` and `x`, `y` of
  weights `α`, `β`, the weight-`(α + β)` component of `T ⁅S x, S y⁆` is
  `gr T ⁅gr S x, gr S y⁆`. Proof: `S x = gr S x + r` with `r` of weight `> α`, similarly for `y`;
  the three cross brackets have weight `> α + β`, which `T` preserves and `projEq` kills.
- `gr_inv_eq_one`: the inverse of a lower unipotent unit is lower unipotent;
  `gr_mul_gr_inv`: `gr p` and `gr p⁻¹` are inverse to each other for an upper unit `p`.

Let `ℓ`, `p` be units with `ℓ` upper for `-w` with `gr ℓ = 1`, and `p` upper.

- `gr_lie_of_factorization`: if `ℓ p` is a Lie algebra automorphism, then `gr p` is a Lie algebra
  endomorphism. Proof: `p ⁅p⁻¹ x, p⁻¹ y⁆ = ℓ⁻¹ ⁅ℓ x, ℓ y⁆`. On basis vectors `x = b i`,
  `y = b j`, the weight-`(w i + w j)` component of the left side is `gr p ⁅gr p⁻¹ x, gr p⁻¹ y⁆`
  (`projEq_lie` for `w`) and that of the right side is `⁅x, y⁆` (`projEq_lie` for `-w`, where
  `gr ℓ = gr ℓ⁻¹ = 1`). By bilinearity (`LinearMap.ext_basis`) `gr p ⁅gr p⁻¹ x, gr p⁻¹ y⁆ =
  ⁅x, y⁆` for all `x`, `y`; substitute `x ↦ gr p x`.
- `gr_apply_of_factorization`: if `ℓ p` fixes a vector `z` of weight `c`, so does `gr p`
  (compare the weight-`c` components of `p z = ℓ⁻¹ z`).
- `gr_commute_of_factorization`: if a weight-preserving `C` commutes with `ℓ p`, it commutes with
  `gr p`. Proof: `p C p⁻¹ = ℓ⁻¹ C ℓ`; apply the multiplicative map `gr` (`gr_mul`) to both sides
  for `w` and for `-w`.
