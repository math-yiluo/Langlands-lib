# Slices of the centralizer of a regular point

Module `Langlands.Representation.RealReductive.UnitaryCartan.RegularSlices`.

Let `G = productUnitaryGroup ι n p` be the unitary group of the signature adjoint
`σ = productUnitaryInvolution ι n p` on `A = ProductMatrices ι n = ι → M_n(ℂ)` (module
`Langlands.Representation.RealReductive.UnitaryCartan`). On a factor, `σ(X)_i = J_i X_i^* J_i`
with `J_i` the diagonal signature matrix, so `σ` acts on diagonal matrices by complex conjugation
of the entries. A point of `G` is regular (`IsRegularPoint`) when each factor has `n` distinct
eigenvalues; two points are stably conjugate (`IsStablyConjugate`) when they are conjugate in
`Aˣ = ∏_i GL_n(ℂ)`. For `γ ∈ G`, `pointCentralizer ι n p γ` is its centralizer in `G`.

For a finite index type `ι`, the main theorem gives, around a regular point `γ₀`, an open piece
`U` of the centralizer of `γ₀` that meets every stable class near `γ₀` exactly once. It is the
local form of the fact that the regular part of a Cartan subgroup is a transversal for stable conjugacy near a regular point
(the eigenvalues are local coordinates on the Cartan subgroup and determine the stable class).
It is the covering step of a Weyl integration formula for stable orbital integrals.

## Main theorem

`exists_regularSlice` assumes that the index type `ι` is finite (`[Fintype ι]`), so that `G` is a
finite product of unitary groups. For `hγ₀ : IsRegularPoint ι n p γ₀` there are a set
`U ⊆ pointCentralizer ι n p γ₀` and a set `N ⊆ ι → Fin n → ℂ` such that

1. `U` is open in the centralizer and contains `γ₀`;
2. every point of `U` is regular;
3. two points of `U` whose factors have the same characteristic polynomials are equal;
4. `N` is a neighbourhood of the coefficients `(i, k) ↦ coeff_k(charpoly(γ₀_i))`, `k < n`, of the
   characteristic polynomials of `γ₀`;
5. every `g ∈ G` whose coefficients `(i, k) ↦ coeff_k(charpoly(g_i))` lie in `N` is stably
   conjugate to a point of `U`.

### Proof

*Frame.* `exists_frame` diagonalizes `γ₀`: there are injective `λ_i : Fin n → ℂ`, roots of
`charpoly(γ₀_i)`, and a unit `P ∈ Aˣ` with `γ₀ P = P Λ`, `Λ = diag(λ)`. A point `u` of the
centralizer commutes with `γ₀`, so `P⁻¹ u P` commutes with `Λ`, whose factors have distinct
entries; hence `P⁻¹ u P = diag(d(u))` is diagonal (`eq_diagonal_of_commute_diagonal`). The
coordinates `d(u)_{i,k}` are continuous in `u`, and `charpoly(u_i) = ∏_k (X - d(u)_{i,k})`
(`charpoly_conj_diagonal`).

*Unitarity of a diagonal conjugate.* For units `P` and `d`, `P d P⁻¹ ∈ G` if and only if
`σ(d) Q d = Q` with `Q = σ(P) P` (`conj_mem_unitary_iff_frame`, a direct computation from
`x ∈ G ⟺ x σ(x) = 1`). For a diagonal `d` this reads, entry by entry,
`conj(d_{i,a}) Q_{i,a,b} d_{i,b} = Q_{i,a,b}` (`frame_condition_iff`). Applied to `d = Λ`, which
gives `γ₀ ∈ G`: whenever `Q_{i,a,b} ≠ 0`, `conj(λ_{i,a}) λ_{i,b} = 1`.

*The slice.* Choose `ε > 0` with `|λ_{i,k} - λ_{i,k'}| ≥ 3ε` for `k ≠ k'`, and put
`U = {u | |d(u)_{i,k} - λ_{i,k}| < ε for all i, k}`. It is open, contains `γ₀`
(`d(γ₀) = λ`), and on it each `d(u)_i` is injective, so the points of `U` are regular. If
`u, u' ∈ U` have the same characteristic polynomials, the roots `d(u)_{i,k}` and `d(u')_{i,k}`
agree as multisets; the separation by `3ε` matches `d(u)_{i,k}` with `d(u')_{i,k}`, so
`d(u) = d(u')` and `u = P d(u) P⁻¹ = u'`.

*The neighbourhood `N`.* Choose `0 < δ ≤ ε` such that `|z - λ_{i,k}| < δ` implies
`|conj(z)⁻¹ - conj(λ_{i,k})⁻¹| < ε`, and let `N` be the set of coefficient families `c` with
`|λ_{i,k}^n + Σ_{m<n} c_{i,m} λ_{i,k}^m| < δ^n` for all `i, k`. It is open and contains the
coefficients of `γ₀` (the value there is `charpoly(γ₀_i)(λ_{i,k}) = 0`; `eval_charpoly_eq_sum`).

*Eigenvalue tracking.* Let `g ∈ G` have coefficients in `N`. Then
`|charpoly(g_i)(λ_{i,k})| < δ^n`, so the monic polynomial `charpoly(g_i)` of degree `n` has a
root `ν_{i,k}` with `|ν_{i,k} - λ_{i,k}| < δ`
(`Langlands.Plancherel.complexPolynomial_exists_mem_roots_norm_sub_lt`). By the separation,
the `ν_{i,k}` are distinct for fixed `i`, so `g_i` is diagonalizable with eigenvalues `ν_i`
(`exists_mul_eq_mul_diagonal`, `roots_charpoly_of_mul_eq_mul_diagonal`), and `g` is conjugate
in `Aˣ` to `diag(ν)`.

*The relation persists.* The roots of `charpoly(g_i)` are stable under `z ↦ conj(z)⁻¹`
(`isRoot_charpoly_inv_star`: from `g σ(g) = 1`, `w - g_i = w g_i J (g_i - z)^* J` with
`w = conj(z)⁻¹`, so a root `z` gives a root `w`). If `Q_{i,a,b} ≠ 0`, then
`λ_{i,b} = conj(λ_{i,a})⁻¹`, and the root `conj(ν_{i,a})⁻¹` of `charpoly(g_i)` lies within `ε` of
`λ_{i,b}`; by the separation it is `ν_{i,b}`. Hence `conj(ν_{i,a}) Q_{i,a,b} ν_{i,b} = Q_{i,a,b}`
for all `i, a, b`, and `v = P diag(ν) P⁻¹ ∈ G` (`frame_condition_iff`,
`conj_mem_unitary_iff_frame`). The point `v` commutes with `γ₀ = P Λ P⁻¹` (diagonal matrices
commute), `d(v) = ν`, so `v ∈ U`; and `v` and `g` are both conjugate in `Aˣ` to `diag(ν)`, hence
stably conjugate.

## Auxiliary statements

Matrices over `ℂ`:

- `eq_diagonal_of_commute_diagonal`: a matrix commuting with a diagonal matrix with distinct
  entries is diagonal.
- `exists_mul_eq_mul_diagonal`: a matrix `M` with `n` distinct eigenvalues `r_k` (roots of
  `charpoly M`) satisfies `M P = P diag(r)` for some invertible `P`; the eigenvectors are
  linearly independent (`Module.End.eigenvectors_linearIndependent'`).
- `charpoly_conj_diagonal`: `charpoly(P diag(d) P⁻¹) = ∏_k (X - d_k)`.
- `roots_prod_X_sub_C_fin`: the roots of `∏_k (X - d_k)` are the multiset of the `d_k`.
- `eval_charpoly_eq_sum`: `charpoly(M)(t) = t^n + Σ_{m<n} coeff_m(charpoly M) t^m`.
- `ne_zero_of_isRoot_charpoly`: an eigenvalue of an invertible matrix is nonzero.
- `roots_charpoly_of_mul_eq_mul_diagonal`: if `M P = P diag(r)` with `P` invertible, the roots of
  `charpoly M` are the multiset of the `r_k`.

Involutions (for any real algebra with an algebra involution `σ`):

- `conj_mem_unitary_iff_frame`: `P d P⁻¹` is unitary if and only if `σ(d) (σ(P) P) d = σ(P) P`.

Units and diagonal matrices of `A = ι → M_n(ℂ)`:

- `unitFactor P i`: the factor of `P ∈ Aˣ` at `i`, as a unit of `M_n(ℂ)`, with `unitFactor_val`
  and `unitFactor_inv_val`; `unitOfFactors`: the unit of `A` with given factors.
- `diagonalMatrices ν`: the family of diagonal matrices `diag(ν_i)`; `diagonalUnit ν hν`: the same
  as a unit when all `ν_{i,k} ≠ 0`; `involution_diagonalMatrices`: `σ(diag(ν)) = diag(conj ν)`;
  `diagonalMatrices_mul_diagonalMatrices`.
- `exists_frame`, `frame_condition_iff`, `isRoot_charpoly_inv_star`: as in the proof above.
