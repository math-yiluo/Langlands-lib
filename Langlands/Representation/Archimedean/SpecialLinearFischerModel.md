# The polynomial model of `𝔤𝔩_n(ℂ)` and the Fischer inner product

This module builds a representation of `𝔤𝔩_n(ℂ)` by derivations on polynomials in the entries
of an `n × n` matrix of variables. It also builds a positive definite Hermitian form on these
polynomials, the Fischer inner product. For this form `X ∈ 𝔤𝔩_n(ℂ)` is adjoint to its
conjugate transpose. Hence every `X` with `Xᴴ = -X` acts by a skew-Hermitian operator. All
declarations are in namespace `Langlands.Archimedean.SpecialLinearFischer`. The module
`SpecialLinearUnitaryTrickProof` uses this model to prove Weyl's unitary trick for
`𝔰𝔩_n(ℂ)`.

## Definitions

- `Poly n`: the polynomial ring `ℂ[x_{jk}]`, `MvPolynomial (Fin n × Fin n) ℂ`. The variable
  `x_{jk}` is `MvPolynomial.X (j, k)`.
- `der X`, for `X : Matrix (Fin n) (Fin n) ℂ`: the `ℂ`-derivation `D_X` of `Poly n` with
  `D_X(x_{jk}) = Σ_l X_{lj} x_{lk}` (`der_X`). It is defined by `MvPolynomial.mkDerivation`.
- `derLin`: `X ↦ D_X` as a `ℂ`-linear map into derivations (`derLin_apply`).
- `mfact α`: the multi-factorial `α! = ∏_v (α_v)!` of an exponent vector
  `α : (Fin n × Fin n) →₀ ℕ`.
- `fischer p q`: the Fischer inner product `⟨p, q⟩ = Σ_α conj(p_α) q_α α!`. Here `p_α` is the
  coefficient of the monomial `x^α`, and the sum runs over the support of `p`. The form is
  conjugate-linear in the first argument, which is Mathlib's convention for inner products.

## Results

The derivations `D_X`:

- `derivation_sum_apply`: a finite sum of derivations is evaluated termwise.
- `der_eq_sum`: `D_X = Σ_{i,j,k} X_{ij} x_{ik} ∂/∂x_{jk}`.
- `der_apply`: `D_X p = Σ_{i,j,k} X_{ij} (x_{ik} · ∂p/∂x_{jk})`.
- `der_add`, `der_smul`, `der_sub`, `der_zero`: `X ↦ D_X` is linear.
- `der_commutator`: `D_{XY - YX} = [D_X, D_Y]`. So `X ↦ D_X` is a Lie algebra homomorphism
  from `𝔤𝔩_n(ℂ)` to the derivations of `Poly n`.

The Fischer inner product:

- `mfact_pos`: `α! > 0`. `mfact_add_single`: `(α + e_v)! = (α_v + 1) · α!`.
- `fischer_eq_sum`, `fischer_eq_sum'`: the defining sum may run over any finite set of
  exponents containing the support of `p` (respectively of `q`).
- `fischer_add_left`, `fischer_smul_left` (`⟨c p, q⟩ = conj(c) ⟨p, q⟩`),
  `fischer_add_right`, `fischer_smul_right` (`⟨p, c q⟩ = c ⟨p, q⟩`), `fischer_zero_left`,
  `fischer_zero_right`, `fischer_sum_left`, `fischer_sum_right`: sesquilinearity.
- `star_fischer`: `conj ⟨q, p⟩ = ⟨p, q⟩`.
- `fischer_self`, `fischer_self_nonneg`: `⟨p, p⟩` is the real number
  `Σ_α |p_α|² α! ≥ 0`. `eq_zero_of_fischer_self`: `⟨p, p⟩ = 0` implies `p = 0`.
- `fischer_monomial_left`: `⟨c x^β, q⟩ = conj(c) q_β β!`.
- `fischer_X_mul`: `⟨x_v p, q⟩ = ⟨p, ∂q/∂x_v⟩`. `fischer_pderiv`:
  `⟨∂p/∂x_v, q⟩ = ⟨p, x_v q⟩`.
- `fischer_der` (contravariance): `⟨D_X p, q⟩ = ⟨p, D_{Xᴴ} q⟩`.
- `fischer_der_skew`: if `Xᴴ = -X`, then `⟨D_X p, q⟩ + ⟨p, D_X q⟩ = 0`.

Homogeneity:

- `der_isHomogeneous`: `D_X` maps homogeneous polynomials of degree `d` to homogeneous
  polynomials of degree `d`.

## Mathematical background and proofs

The form `⟨p, q⟩ = Σ_α conj(p_α) q_α α!` is known as the Fischer inner product. Its key
property is that multiplication by a variable is adjoint to differentiation in that variable.
On monomials both `⟨x_v x^β, x^γ⟩` and `⟨x^β, ∂x^γ/∂x_v⟩` vanish unless `γ = β + e_v`, and
then they equal `(β + e_v)!` and `γ_v β! = (β_v + 1) β!` respectively. `fischer_X_mul` proves
this by induction on `p` over monomials, using `mfact_add_single`. `fischer_pderiv` follows
by conjugate symmetry.

`fischer_der` expands `D_X` by `der_apply` and moves each `X_{ij} x_{ik} ∂/∂x_{jk}` across the
form: it becomes `conj(X_{ij}) x_{jk} ∂/∂x_{ik}`. Summing gives `D_{Xᴴ}`, since
`(Xᴴ)_{ji} = conj(X_{ij})`. If `Xᴴ = -X`, then `D_{Xᴴ} = -D_X`, which gives
`fischer_der_skew`.

`der_commutator` checks the identity on the variables, which suffices since two derivations
of a polynomial ring agree once they agree on the variables. On `x_{jk}` both sides equal
`Σ_{l,m} (X_{lm} Y_{mj} - Y_{lm} X_{mj}) x_{lk}`.

`der_isHomogeneous` uses `der_apply`: each term `x_{ik} ∂p/∂x_{jk}` of a homogeneous `p` of
degree `d` is homogeneous of degree `d`. The constant case `d = 0` is treated separately.
