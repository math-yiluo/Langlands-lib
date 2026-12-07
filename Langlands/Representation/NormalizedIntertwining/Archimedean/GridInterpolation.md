# Separately finite-dimensional functions are finite sums of products

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.GridInterpolation`.

This module is pure linear algebra. It holds the step "a function that lies in a
finite-dimensional space in each variable separately is a finite sum of products of functions of
one variable". The archimedean argument applies it to a function on the block Levi
`M = ∏_i GL_{N_i}(F)` whose partial functions in each block are K-finite vectors of a principal
series.

## Main statements

- `exists_finset_interpolation W`: let `W` be a finite-dimensional complex subspace of the functions
  `X → ℂ` on a set `X`. Then there are a finite set `S ⊆ X` and functions `e x ∈ W` (`x ∈ X`) such
  that every `v ∈ W` satisfies
  `v y = ∑_{x ∈ S} v(x) · e_x(y)` for all `y ∈ X`.
- `exists_grid_interpolation W Φ hΦ`: let `ι` be a finite index set, `X i` sets, `W i` finite-
  dimensional complex subspaces of the functions on `X i`, and `Φ` a complex function on
  `∏_i X i` such that, for every `i` and every point `m`, the partial function
  `x ↦ Φ(m with its coordinate i replaced by x)` (`Function.update m i x`) lies in `W i`
  (hypothesis `hΦ`). Then there are a finite set `s` of points of `∏_i X i` and functions
  `e i x ∈ W i` such that
  `Φ(m) = ∑_{p ∈ s} Φ(p) · ∏_i e_{i, p_i}(m_i)` for every `m`.
- `exists_sum_prod_of_separately_mem W Φ hΦ`: under the same hypotheses, there are a finite type
  `T`, coefficients `a_t ∈ ℂ` and functions `w_{t,i} ∈ W i` with
  `Φ(m) = ∑_{t ∈ T} a_t ∏_i w_{t,i}(m_i)` for every `m`.

## Proofs

`exists_finset_interpolation`. For a finite set `S ⊆ X` let `r_S : W → ℂ^S` be restriction to
`S`. Choose `S` for which the kernel of `r_S` has the smallest dimension (`Nat.find`). This kernel
is zero: a nonzero `v` in it is nonzero at some point `y`, and then the kernel of `r_{S ∪ {y}}` is
strictly smaller because it lies in the kernel of `r_S` but does not contain `v`. This contradicts
minimality (`Submodule.finrank_lt_finrank_of_lt`). An injective linear map has a linear left
inverse `L` (`LinearMap.exists_leftInverse_of_injective`). Write `r_S v = ∑_{x ∈ S} v(x) δ_x`,
where `δ_x` is the indicator vector of `x`. Then `v = L(r_S v) = ∑_{x ∈ S} v(x) L(δ_x)`, and
`e_x := L(δ_x)` for `x ∈ S` (`e_x := 0` otherwise).

`exists_grid_interpolation`. Choose `S_i` and `e_i` as above for every `W i`. Interpolating in the
variable `j` alone gives
`Φ(m) = ∑_{x ∈ S_j} Φ(m with coordinate j replaced by x) · e_{j,x}(m_j)` (`hP`). For a finite set
`J` of variables, let `U_J(m)` be the set of points `p` with `p_i ∈ S_i` for `i ∈ J` and
`p_i = m_i` for `i ∉ J` (`Fintype.piFinset`). Induction on `J` (`Finset.induction_on`) proves
`Φ(m) = ∑_{p ∈ U_J(m)} Φ(p) ∏_{i ∈ J} e_{i,p_i}(m_i)`. For `J = ∅` the set `U_∅(m)` is `{m}`. For
`J ∪ {j}` with `j ∉ J`, apply `hP` in the variable `j` and then the induction hypothesis at each
point `m with coordinate j replaced by x`. Combine the resulting double sum over `x ∈ S_j` and
`p ∈ U_J(m with coordinate j replaced by x)` into one sum over `U_{J ∪ {j}}(m)`
(`Finset.sum_comm'`), since then `x = p_j`. For `J` the whole index set, `U_J(m)` is the full grid
`∏_i S_i` and does not depend on `m`.

`exists_sum_prod_of_separately_mem` takes `T` to be the grid `s` as a type, `a_p = Φ(p)` and
`w_{p,i} = e_{i,p_i}`.
