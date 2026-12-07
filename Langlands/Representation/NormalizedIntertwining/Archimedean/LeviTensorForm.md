# Tensor products of invariant forms on functions on the block Levi

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTensorForm`.

Fix `F` with `RCLike F` (`ℝ` or `ℂ`), a block shape `B` of `N` and blocks `π`. The Library
realizes the algebraic tensor product of the `(𝔤, K)`-modules `(π_i)_K` of the blocks as the
space `kFiniteLeviProduct π` of functions on the block Levi spanned by the products
`kFiniteProduct π v = (m ↦ ∏_i v_i(m_i))` (module `Archimedean.Adjoint`). This module shows
that the realization is faithful and uses it to turn invariant positive forms `h_i` on the
blocks into one sesquilinear form `H` on functions on the block Levi with
`H(⊗ v_i, ⊗ w_i) = ∏_i h_i(v_i, w_i)`. Forms of this kind are the forms `H₀`, `H` in the
adjoint statement `AdjointFor`.

## Definitions

- `blockEval b g`: evaluation at `g` as a linear functional on the `K`-finite vectors of a
  block `b`.
- `leviTensorMap π : (⨂[ℂ] i, (π i)_K) →ₗ[ℂ] (B.Levi F → ℂ)`: the linear map sending
  `v_1 ⊗ ⋯ ⊗ v_m` to `m ↦ ∏_i v_i(m_i)`, built from the product functionals
  `Langlands.FiniteTensor.productFunctional` of the evaluations.
- `coreForm c L`: the sesquilinear form `(x, y) ↦ c(L x, L y)` obtained from an inner product
  core `c` on `V` and a linear map `L : W → V`.

## Main results

- `leviTensorMap_tprod`: `leviTensorMap π (⊗ v_i) = kFiniteProduct π v`.
- `leviTensorMap_injective`: the realization is injective. Point evaluations separate the
  vectors of each block, so their product functionals separate the tensor product
  (`Langlands.FiniteTensor.productFunctional_separates`).
- `range_leviTensorMap`: its image is `kFiniteLeviProduct π`.
- `coreForm_apply`: `coreForm c L x y = c(L x, L y)`.
- `exists_leviForm`: for invariant positive forms `h_i` on the blocks there is a sesquilinear
  form `H` on functions on the block Levi with
  - `H(kFiniteProduct π v, kFiniteProduct π w) = ∏_i h_i(v_i, w_i)`;
  - `conj (H ψ φ) = H φ ψ` for all `φ`, `ψ`;
  - `0 ≤ Re H(φ, φ)` for all `φ`;
  - `H(φ, φ) = 0` implies `φ = 0` for `φ ∈ kFiniteLeviProduct π`.

## Proof of `exists_leviForm`

The Library's theorem `Langlands.FiniteTensor.invariantPositiveForm` gives an invariant
positive form `b_T` on `⨂_i (π_i)_K` with `b_T(⊗ v_i, ⊗ w_i) = ∏_i h_i(v_i, w_i)`. Since
`leviTensorMap π` is injective, it has a linear left inverse `L` on all functions on the
block Levi (`LinearMap.exists_leftInverse_of_injective`). Put `H = coreForm b_T L`. On the
image `kFiniteLeviProduct π`, `H` is `b_T` transported along `leviTensorMap π`, hence
positive definite there. Hermitian symmetry and nonnegativity hold everywhere because they
hold for `b_T`.

## Origin

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1 (4), printed p. 607: the adjoint relation of the normalized operators, stated
  with Hermitian forms on the induced representations of unitary blocks.
- The construction of `H` is internal to the Library: it is the tensor product of the forms
  `h_i`, transported to the Library's realization of the tensor product as functions on the
  block Levi.
