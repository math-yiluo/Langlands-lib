# The weight inequality for the Dirac inequality on `GL_n(ℂ)`

`Langlands/Representation/RealReductive/DiracWeightInequalityStatement.lean` states a
combinatorial inequality between weights of `𝔤𝔩_n`
(`Langlands.RealReductive.Dirac.DiracWeightInequalityStatement`). The file states it and
does not prove it.

## Statement

Weights are vectors in `ℝⁿ` with the standard inner product. `glRho n` is
`ρ = ((n-1)/2, (n-3)/2, …, -(n-1)/2)`, the half sum of the positive roots of `𝔤𝔩_n` for the
upper triangular Borel subalgebra, indexed by `p = 0, …, n - 1`.

Let `λ : Fin n → ℝ` satisfy `λ_i - λ_j ≥ 2 (j - i)` whenever `i < j`, so consecutive
entries differ by at least `2`. Let `x ≠ 1` be a permutation of `Fin n`. Put
`μ_i = λ_i + λ_{x(i)}`.

- `η` is the decreasing rearrangement of `μ`. In the statement it is `η_p = μ_{σ p}` for
  any permutation `σ` that makes `p ↦ μ_{σ p}` antitone.
- `γ` is the decreasing rearrangement of `η - ρ`. In the statement it is
  `γ_p = (η - ρ)_{τ p}` for any permutation `τ` that makes `p ↦ (η - ρ)_{τ p}` antitone.

The conclusion is `∑_p (γ_p + ρ_p)² < ∑_p (2 λ_p)²`, that is, `‖dom(η - ρ) + ρ‖² < ‖2λ‖²`.

The rearrangements are unique as vectors, so the conclusion does not depend on the choice of
`σ` and `τ` when there are ties.

## Role and normalization

The inequality is used for `λ = -w₀κ + ρ` with `κ` strictly decreasing and integral; such
`λ` satisfy the hypothesis. The statement itself is formulated for every real `λ` whose
consecutive entries differ by at least `2`. For `λ = -w₀κ + ρ`:

- `(λ, -w₀λ)` is the infinitesimal character, for `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`, of the
  finite-dimensional representation attached to `κ`.
- The exponents `λ_i - λ_{x(i)}` and `λ_i + λ_{x(i)}` are integers, so
  `z ↦ z^{λ_i} z̄^{-λ_{x(i)}}` are characters of `ℂˣ`. The Langlands quotients of `GL_n(ℂ)`
  with this infinitesimal character are attached to permutations `x` with these characters.
  The lowest `U(n)`-type of the corresponding principal series has highest weight `η`.
- The spin module `S` of `𝔭 ≅ 𝔨` is, as a `𝔨`-module, a multiple of `V_ρ`.
  Parthasarathy–Ranga Rao–Varadarajan 1967, Corollary 1 to Theorem 2.1 (printed p. 394),
  gives the component of highest weight `γ = dom(η - ρ)` of `V_η ⊗ V_ρ`. This component is a
  representation of `𝔨 = 𝔲(n)`. When `γ` is not integral it integrates only to the spin
  double cover of `U(n)`, not to `U(n)`; for example `κ = (1, -1)` and `x` the transposition
  give `λ = (3/2, -3/2)`, `η = (0, 0)` and `γ = (1/2, -1/2)`.
- The intended use is Parthasarathy's Dirac inequality for the Cartan decomposition
  `𝔤𝔩_n(ℂ) = 𝔲(n) ⊕ i𝔲(n)`, with the formula for `D²` of Borel–Wallach 2000, II.6.11
  (printed p. 46), applied to a highest weight vector of weight `γ` in `V ⊗ S`, `V` a unitary
  Harish-Chandra module. In the normalization in which `x = 1` gives equality it requires
  `‖γ + ρ‖² ≥ ‖2λ‖²`; the inequality stated here violates that bound for every `x ≠ 1`.
  For connected semisimple groups with finite centre the corresponding inequality is
  Vogan–Zuckerman 1984, Lemma 4.2 (printed p. 68). `GL_n(ℂ)` has a positive-dimensional
  centre, so its reductive form, which keeps the central parts of both Casimir elements, is
  the one needed.

The normalization is the one in which `x = 1` gives equality: then `η = 2λ`, `η - ρ` is
already decreasing, and `γ + ρ = 2λ`. For `GL_1` the statement is empty, since every
permutation of `Fin 1` is `1`. For `GL_2` with `λ = (a, b)`, `a - b ≥ 2` and `x` the
transposition, `η = (a + b, a + b)` and `γ + ρ = (a + b + 1, a + b - 1)`. The inequality
reads `2(a + b)² + 2 < 4a² + 4b²`, that is, `(a - b)² > 1`.

The hypothesis that consecutive entries differ by at least `2` cannot be weakened to `1`.
For `λ = ρ` and `x = w₀` the two sides are equal; this is the case of the trivial
representation.
