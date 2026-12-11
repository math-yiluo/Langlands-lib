# The Dirac inequality for `GL_n(ℂ)` on highest weight vectors of `U(n)`-types

Module: `Langlands.Representation.RealReductive.ComplexDiracBoundStatement`.

This file states, as the proposition `Langlands.RealReductive.ComplexDiracBoundStatement`,
the form of Parthasarathy's Dirac inequality used to bound the lowest `U(n)`-types of unitary
representations of `GL_n(ℂ)`. It defines two auxiliary objects and does not prove the
statement.

## Setting

The real Lie algebra `𝔤₀ = 𝔤𝔩_n(ℂ)` of `GL_n(ℂ)` has complexification
`𝔤 = 𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` through `X ↦ (X, X̄)`. In the Library this is the Lie algebra
`HarrisUnitaryLieAlgebra n Bool` (factor `false` holomorphic, factor `true` antiholomorphic)
and the map `X ↦ (X, X̄)` is `Langlands.Shimura.ClozelRealPlace.complexification`; the Lie
action `lie` of a `ComplexGroupRepresentation` on its `U(n)`-finite vectors is a
representation of this Lie algebra.

The Cartan decomposition is `𝔤₀ = 𝔨₀ ⊕ 𝔭₀` with `𝔨₀ = 𝔲(n)` (skew-Hermitian matrices) and
`𝔭₀` the Hermitian matrices. The complexification of `𝔨₀` is embedded in `𝔤` by
`Z ↦ (Z, -Zᵀ)`: for skew-Hermitian `Z` one has `Z̄ = -Zᵀ`, and `Z ↦ (Z, -Zᵀ)` is complex
linear and a Lie algebra homomorphism.

## Definitions

* `factorCasimir ρ b = ∑_{p,q} ρ(E_pq^{(b)}) ρ(E_qp^{(b)})`, where `E_pq^{(b)}` is the matrix
  unit `E_pq` placed in the factor `b` (`HarrisUnitaryLieAlgebra.mk (Pi.single b E_pq)`).
  This is the Casimir element of the factor `b` for the trace form; on a highest weight
  vector of weight `μ` (upper triangular Borel subalgebra) it acts by
  `∑_p μ_p² + ∑_{p<q} (μ_p - μ_q) = ‖μ + ρ_c‖² - ‖ρ_c‖²`.
* `compactPair Z = (Z, -Zᵀ)`.

Here `ρ_c = glRho n = ((n-1)/2, (n-3)/2, …, -(n-1)/2)` is the half sum of positive roots of
`𝔤𝔩_n`, defined in `Langlands.Representation.RealReductive.DiracWeightInequalityStatement`.

## The statement

Let `ρ` be a representation of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` on a complex inner product space `V` such
that

1. `ρ(X, X̄)` is skew-Hermitian for every `X ∈ 𝔤𝔩_n(ℂ)` (as for the derivative of a unitary
   representation on its smooth or `U(n)`-finite vectors);
2. `factorCasimir ρ false = c₀` and `factorCasimir ρ true = c₁` for real numbers `c₀`, `c₁`.

Let `W ⊆ V` be a finite-dimensional subspace stable under `ρ(Z, -Zᵀ)` for all
`Z ∈ 𝔤𝔩_n(ℂ)`, containing a highest weight vector `v` of real weight `η` for the action
`Z ↦ ρ(Z, -Zᵀ)` (`GLPRV.IsHighestWeightVector`: `v ≠ 0`, `E_pq v = 0` for `p < q`,
`E_pp v = η_p v`). Let `τ` be a permutation such that `p ↦ η(τ p) - ρ_c(τ p)` decreases.
Then

`2 (c₀ + c₁) + 4 ∑_p ρ_c(p)² ≤ ∑_p (η(τ p) - ρ_c(τ p) + ρ_c(p))²`.

## Mathematical origin

For the form `B(X, Y) = Re tr(XY)` on `𝔤₀` the Casimir element
`Ω_𝔤 = ∑_a x_a² - ∑_i y_i²` (orthonormal frames `x_a` of `𝔭₀`, `y_i` of `𝔨₀`) acts through
`X ↦ ρ(X, X̄)` by `2 (C_false + C_true)`, that is by `2 (c₀ + c₁)`. Parthasarathy's Dirac
inequality (Parthasarathy 1972; Borel–Wallach 2000, II.6.11 and the proof of II.6.12, printed
pp. 46–47) says that on `V ⊗ S`, `S` a spin module of the Clifford algebra of `(𝔭₀, B)`,

`Re ⟨(Ω_𝔨Δ - Ω_𝔤 ⊗ 1 - 1 ⊗ σ(Ω_𝔨)) w, w⟩ ≥ 0`.

The spin module contains a highest weight vector of weight `ρ_c` for the complexified
action of `𝔨₀`, and the `𝔨`-Casimir acts on the corresponding Casimir eigenspace by
`3 ‖ρ_c‖²`. The tensor product `W ⊗ (that eigenspace)` contains a highest weight vector of
weight `(η - ρ_c)∘τ`, the dominant rearrangement of `η + w₀ρ_c = η - ρ_c`, by
Parthasarathy–Ranga Rao–Varadarajan 1967, Corollary 1 to Theorem 2.1 (formula (2.26), printed
p. 394). On it `Ω_𝔨Δ` acts by `‖(η - ρ_c)∘τ + ρ_c‖² - ‖ρ_c‖²`, and the inequality becomes
the displayed bound.

## Normalization checks

* The trivial representation: `c₀ = c₁ = 0`, `η = 0`, and `τ` with `-ρ_c(τ p)` decreasing is
  the reversal, so `-ρ_c(τ p) = ρ_c(p)` and the right side is `‖2 ρ_c‖² = 4 ‖ρ_c‖²`:
  equality.
* `n = 1`: `ρ(x, y) = a x + b y`; skewness of `ρ(X, X̄)` for all `X ∈ ℂ` forces `b = -ā`, so
  `c₀ = a²`, `c₁ = ā²`, the compact action is `Z ↦ 2 Re(a) Z`, `η = 2 Re a`, and the bound
  reads `4 Re(a²) ≤ 4 (Re a)²`, true since `Re(a²) = (Re a)² - (Im a)²`.
* Application to infinitesimal characters: if the centre of `U(𝔤)` acts as on the
  irreducible finite-dimensional representation of highest weight `(-w₀κ, κ)`, then
  `c₀ = c₁ = ‖λ‖² - ‖ρ_c‖²` with `λ = -w₀κ + ρ_c` (note `-w₀(κ + ρ_c) = λ`), so the bound reads
  `‖(η - ρ_c)∘τ + ρ_c‖² ≥ ‖2λ‖²`, the bound that
  `Langlands.RealReductive.Dirac.DiracWeightInequalityStatement` contradicts unless the
  permutation there is trivial.

## Sources

* R. Parthasarathy, *Dirac operator and the discrete series*, Ann. of Math. 96 (1972),
  1–30 (the inequality).
* A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
  reductive groups*, 2nd ed., 2000: II.6.11 (formula for `D²`, printed p. 46) and the proof
  of II.6.12 (printed pp. 46–47).
* K. R. Parthasarathy, R. Ranga Rao and V. S. Varadarajan, *Representations of complex
  semi-simple Lie groups and Lie algebras*, Ann. of Math. 85 (1967), Theorem 2.1 and
  Corollary 1, formula (2.26), printed pp. 392–394.
