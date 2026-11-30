# Polynomial and polynomial exponential functions on a real vector space

Module `Langlands.Analysis.PolynomialExponentialLimitLoose`, namespace
`Langlands.Analysis.PolyExpLimit`. It imports `Langlands.Analysis.PolynomialExponentialLimitStatement`
(for `IsPolyExpWithin`, and through it `Langlands.Global.polynomialFunctions` and
`Langlands.Global.polynomialFunctions_comp_linear`) and
`Langlands.Analysis.PolynomialExponentialLimitOneDim` (for one-variable sums and the bidiagonal
system), and Mathlib's products of submodules and covering of a vector space by finitely many
subspaces. It provides the results on a real vector space `V` that the proof of Lapid's Lemma 1 in
`Langlands.Analysis.PolynomialExponentialLimitProof` uses. Unless stated otherwise, `V` is an
arbitrary real vector space without topology.

## Role and origin

Lapid (2011, §4, printed pp. 314–316; PDF pp. 323–325 of the volume) works with the space of all
polynomial exponential functions `∑ᵢ Pᵢ(v) e^{⟨λᵢ, v⟩}` on a finite-dimensional real vector
space. In Lean, `loose V` is this space with unrestricted degrees and exponents. Its finite
presentations let the limit proof recover the exponent and degree bounds of `PE_{≤ l}(A)`, and
its uniqueness theorem identifies limits that agree on a nonempty open set.

## Polynomial functions

Here `polynomialFunctions V M` is the complex span of products of at most `M` real-linear forms
(`Langlands.Global.polynomialFunctions`).

- `pol_mono`, `prod_mem_pol`, `const_mem_pol`, `form_mem_pol`: monotonicity in the degree bound,
  and membership of products of forms, of constants and of single forms.
- `mul_mem_pol`: the product of polynomial functions of degrees at most `a` and `b` has degree at
  most `a + b`.
- `prod_affine_mem_pol`, `pol_translate`: products of `k` affine functions `ℓⱼ + cⱼ` have degree
  at most `k`. Hence `v ↦ P(v + a)` has the same degree bound as `P`.
- `exists_line_poly` (**restriction to lines**): for `P` of degree at most `M` and `x, w ∈ V`
  there is a complex polynomial `q` of degree at most `M` with `P(x + t w) = q(t)` for all real
  `t`.
- `homPol V r` is the complex span of products of exactly `r` real-linear forms, the homogeneous
  polynomial functions of degree `r`. `homPol_le_pol` places it inside `polynomialFunctions V r`,
  and `homPol_smul` gives `H(t w) = tʳ H(w)`.
- `exists_homogeneous` (**homogeneous components**): a polynomial function of degree at most `M`
  is `∑_{r ≤ M} H_r` with `H_r ∈ homPol V r`. This follows by span induction from the case of a
  product of forms.
- `exists_separating`: for a finite set `F` of real-linear maps `V → ℂ` there is a vector `w` at
  which distinct members of `F` take distinct values. The kernels of the differences of distinct
  members are proper subspaces, and a real vector space is not a finite union of proper subspaces
  (Mathlib's `Submodule.exists_forall_notMem_of_forall_ne_top`).
- `eq_zero_of_generic`: a polynomial function that vanishes at every such *generic* vector `w`
  vanishes identically. Fix a generic `w₁` and any `w₀`. On the line `w₀ + s w₁`, the members of
  `F` collide only at finitely many `s`. So the polynomial `s ↦ H(w₀ + s w₁)` has infinitely many
  roots and is `0`, and in particular `H(w₀) = 0`.

## The loose class

`loose V` is the complex span of the functions `v ↦ P(v) e^{κ(v)}`, where `P` is a polynomial
function of some degree and `κ : V →ₗ[ℝ] ℂ`.

- `pol_mul_exp_mem_loose`, `pol_mem_loose`, `const_mem_loose`: the generators, polynomial
  functions and constants are loose.
- `mul_mem_loose`: loose functions form a ring under pointwise multiplication, since
  `e^{κ} e^{κ'} = e^{κ + κ'}`.
- `comp_linear_mem_loose`: composing with a real-linear map `L : W → V` maps `loose V` into
  `loose W`.
- `mem_loose_of_isPolyExpWithin`: every member of `PE_{≤ l}(A)` is loose.
- `mono_mem_loose`, `sol_mem_loose`: the monomial exponentials `mono r j` and every solution
  `t ↦ sol N r Y t` of a bidiagonal system are loose functions of one real variable. The second
  uses `sol_eq_sum_mono`.
- `exists_fin_repr`, `exists_repr`: a loose function has a presentation `∑ᵢ Rᵢ e^{κᵢ}` with one
  common degree bound `M`. Grouping equal exponents gives a presentation
  `∑_{κ ∈ K} R_κ e^{κ}` over a finite set `K` of distinct exponents.
- `isPolyExpWithin_of_finset`: conversely, a presentation `f = ∑_{κ ∈ K} R_κ e^{κ}` over a finite
  set `K ⊆ A` with `R_κ` of degree at most `D κ` and `∑_{κ ∈ K} (D κ + 1) ≤ l` shows
  `IsPolyExpWithin A l f`. The proof re-indexes `K` by `Fin (card K)`.

## Restriction to lines and uniqueness

- `exists_line_sol_shape`: on the line `t ↦ x + t w`, a sum `∑ₖ P_k e^{λ_k}` with `deg P_k ≤ d_k`
  equals `sol N r Y` with `N = ∑ₖ (d_k + 1)`, `r = shapeRoots d (fun k => λ_k(w))` and some
  `Y ∈ ℂ^N`. On the line, `P_k(x + t w) e^{λ_k(x + t w)} = e^{λ_k(x)} q_k(t) e^{λ_k(w) t}` with
  `deg q_k ≤ d_k` by `exists_line_poly`, and `ev_eq_sol_shape` applies.
- `exists_line_sol`: every loose function is, on every line, a solution of some bidiagonal
  system.
- `eq_zero_of_eqOn_open` (**uniqueness**): on a real normed space `E`, a loose function vanishing
  on a nonempty open set `U` vanishes identically. For `v ∈ U` and any `x`, the restriction to the
  line through `v` and `x` is `sol N r Y`. It vanishes on the open set of parameters mapped into
  `U`, which contains `0`, so `Y = 0` by `eq_zero_of_sol_eq_zero`. The value at `x` is the value
  at parameter `1`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), §4, printed pp. 314–316 (PDF pp. 323–325 of
the volume): polynomial exponential functions, the uniqueness of their decomposition, and the
class `PE^V_{≤ l}(A)`. The volume PDF is registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
`760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
