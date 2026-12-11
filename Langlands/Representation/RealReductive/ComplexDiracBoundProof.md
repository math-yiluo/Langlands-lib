# Proof of the Dirac inequality for `GL_n(ℂ)` on highest weight vectors of `U(n)`-types

Module: `Langlands.Representation.RealReductive.ComplexDiracBoundProof`.

The theorem `Langlands.RealReductive.complexDiracBound` proves
`Langlands.RealReductive.ComplexDiracBoundStatement`.

## Proof

Given `ρ` on `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` (namespace `Langlands.RealReductive.DiracGL`):

* `π(X) = ρ(X, X̄)` (via `complexification`) is a representation of the real Lie algebra
  `𝔤𝔩_n(ℂ)` by skew-Hermitian operators: additivity and real homogeneity because entrywise
  conjugation is additive and fixes real scalars, the bracket because it is multiplicative.
* `compactLie n : Z ↦ (Z, -Zᵀ)` is a homomorphism of complex Lie algebras, and
  `κ = ρ ∘ compactLie n` agrees with `π` on skew-Hermitian `Y`
  (`compactPair_eq_complexification`, since `Ȳ = -Yᵀ`).
* `casimirOperator_eq`: with `L(Z) = ρ(Z, 0)` (`factorL`) and `R(Z) = ρ(0, Zᵀ)` (`factorR`),
  `π(H) = L(H) + R(H)` for Hermitian `H` (`complexification_herm`, `H̄ = Hᵀ`) and
  `π(Y) = L(Y) - R(Y)` for skew-Hermitian `Y` (`complexification_skew`). By
  `sum_pFrameFin_sq` and `sum_kFrameFin_sq` applied to `L ± R`,
  `Ω_𝔤 = ∑_{p,q} ((L + R)(E_pq)(L + R)(E_qp) + (L - R)(E_pq)(L - R)(E_qp))
        = 2 ∑_{p,q} L(E_pq) L(E_qp) + 2 ∑_{p,q} R(E_pq) R(E_qp)`
  (`add_mul_add_add_sub_mul_sub`), and since `E_pqᵀ = E_qp` the last sum is
  `factorCasimir ρ true` after exchanging `p` and `q`. So `Ω_𝔤 = 2 (c₀ + c₁)`.
* `DiracGL.dirac_bound` with `c = 2 (c₀ + c₁)` gives the inequality.
