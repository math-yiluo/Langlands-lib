# Star algebras of operators whose simple modules have bounded dimension

The module `Langlands.Analysis.OperatorAlgebraFiniteOrbit` (namespace
`Langlands.OperatorAlgebra`) proves `exists_finiteDimensional_invariant`.

## Main result

Let `H` be a nonzero complex Hilbert space, `𝔅 : StarSubalgebra ℂ (H →L[ℂ] H)` and `S` a set
of bounded operators with `s * b = b * s` for `s ∈ S` and `b ∈ 𝔅`. Assume:

- the only closed subspaces `Q` of `H` with `b Q ⊆ Q` for all `b ∈ 𝔅` and `s Q ⊆ Q` for all
  `s ∈ S` are `⊥` and `⊤`;
- there is `N : ℕ` with `Module.rank ℂ (𝔅 ⧸ 𝔪) ≤ N` for every maximal left ideal `𝔪` of `𝔅`
  (Mathlib's `Ideal 𝔅`, which for a noncommutative ring means a left ideal). The quotients
  `𝔅 ⧸ 𝔪` are the simple left `𝔅`-modules.

Then `exists_finiteDimensional_invariant` gives a subspace `M ≠ ⊥` of `H` that is
finite-dimensional and satisfies `b M ⊆ M` for every `b ∈ 𝔅`.

## Auxiliary results

Write `A = 𝔅.topologicalClosure`, the norm closure, a closed star subalgebra containing `1`.

- `eq_zero_of_mem_maximal` (**zero Jacobson radical**): an element `y` of `𝔅` lying in every
  maximal left ideal is zero. Put `z = y* y`, which is self-adjoint and lies in every maximal left
  ideal. If `μ ≠ 0` were in the spectrum of `z`, then `μ` is real, and `u = 1 - μ⁻¹ z` lies in no
  maximal left ideal (otherwise `1` would). Hence `u` has a left inverse `w ∈ 𝔅`. Since `u` is
  self-adjoint, `w` is also a right inverse, so `μ - z = μ u` is invertible, a contradiction. So
  the spectrum of `z` is contained in `{0}`. For self-adjoint `z` the spectral radius is the norm,
  so `z = 0`, and `y = 0` by the C*-identity.
- `standardPolynomial_closure_eq_zero`: under the bound `N`, `A` satisfies the standard identity
  `s_n` for every `n > N²`. By `Langlands.Algebra.standardPolynomial_mem_of_rank_le`, every value
  of `s_n` on `𝔅` lies in every maximal left ideal, so it is zero by the previous item. The set
  where `s_n` vanishes is closed (`continuous_standardPolynomial`), so `s_n` vanishes on the
  closure `A`.
- `closure_prime`: `A` is prime, that is, for nonzero `a, b ∈ A` some `m ∈ A` has
  `a * m * b ≠ 0`. Otherwise the closed span `Q` of `{m b x : m ∈ A, x ∈ H}` is invariant under
  `𝔅` and under `S` (elements of `S` commute with `A` by continuity). `Q = ⊥` would give
  `b = 0`, and `Q = ⊤` would give `a Q = 0`, so `a = 0`.
- `false_of_orthogonal`: in a prime star subalgebra satisfying `s_{2k+1}` there are no `k + 1`
  nonzero, mutually orthogonal, self-adjoint elements. This is
  `Langlands.Algebra.false_of_staircase`; for self-adjoint `F`, `x F F = 0` implies `x F = 0`
  because `(x F)(x F)* = x F F x* = 0` (`mul_eq_zero_of_mul_mul_self_eq_zero`).
- `spectrum_finite`: in a closed, prime star subalgebra satisfying `s_{2k+1}`, every self-adjoint
  element `a` has finite real spectrum. If the spectrum were infinite, choose `k + 1` distinct
  points `λ_i` of it with pairwise distances at least `2δ > 0`. The continuous functional
  calculus applied to the bumps `s ↦ max 0 (δ - |s - λ_i|)` gives `k + 1` self-adjoint elements
  `cfc f_i a` of the closed algebra. They are nonzero (`δ` is in the spectrum of each) and
  mutually orthogonal: the pointwise product of two distinct bumps is zero, since at every `s`
  one of `|s - λ_i|`, `|s - λ_j|` is at least `δ` by the triangle inequality, and
  `cfc_mul` turns this into a zero product of operators. This contradicts
  `false_of_orthogonal`.
- `exists_subprojection`: if `p` is self-adjoint, `y ∈ A` is self-adjoint with `p y = y` and
  `y` is not a multiple of `p`, then `A` contains a projection `q` with `p q = q`, `q ≠ 0` and
  `q ≠ p`. Take a nonzero point `λ` of the finite spectrum of `y` (one exists, because otherwise
  `y = 0 = 0 • p`) and let `q` be the spectral projection `cfc g y`, with `g` the indicator
  function of `{λ}`. Then `q = y (λ⁻¹ q)`, so `p q = q`. Also `q ≠ 0` since `1` is in its
  spectrum. Finally `y q = λ q`, so `q = p` would force `y = y p = λ p`.
- `exists_minimal_projection`: `A` contains a projection `p ≠ 0` such that every self-adjoint
  `y ∈ A` with `p y = y` is a multiple of `p`. By induction on `j`, for every nonzero projection
  `p ∈ A`, either such a minimal projection exists, or there are `j + 1` nonzero mutually
  orthogonal projections in `A` below `p`. In the inductive step, if `p` is not minimal then
  `exists_subprojection` gives `q`. The induction hypothesis applied to `q` gives `j + 1`
  orthogonal projections below `q`, and `p - q` is one more. Starting from `p = 1` with
  `j = k`, the second alternative contradicts `false_of_orthogonal`.
- `corner_eq_smul`: for such a `p` and any `z ∈ A`, `p z p = c • p` for some `c : ℂ`. Write
  `2 p z p = p (z + z*) p - i · p (i (z - z*)) p`, a combination of two self-adjoint elements
  below `p`.

## Proof of the main result

Put `k = N²`. Then `A` satisfies `s_{2k+1}` and is prime. Let `p` be the minimal projection of
`exists_minimal_projection` and choose `ξ = p ξ₀ ≠ 0`. Let `M = 𝔅 ξ`, the image of the
evaluation map `b ↦ b ξ`. It is nonzero (it contains `ξ`) and invariant under `𝔅`. Its dimension
is at most `k`. Otherwise choose an orthonormal family `e_0, …, e_k` in `M`, `β_i ∈ 𝔅` with
`β_i ξ = e_i`, and put `x_i = β_i p ∈ A`. For `i ≠ j`, `corner_eq_smul` gives
`x_i* x_j = p β_i* β_j p = c • p`. Pairing with `ξ` gives
`c ⟪ξ, ξ⟫ = ⟪e_i, e_j⟫ = 0`, so `x_i* x_j = 0`. Then the elements `x_i x_i*` are self-adjoint,
mutually orthogonal and nonzero (`x_i ξ = e_i ≠ 0`). These are `k + 1` such elements of `A`,
contradicting `false_of_orthogonal`.

## Provenance

The result and its proof are internal to the Library. The route has two steps of a classical
kind.

1. For an algebra with zero Jacobson radical, a bound `N` on the dimensions of its simple left
   modules gives the standard identity `s_n` for `n > N²`: every value of `s_n` lies in each
   maximal left ideal, hence in their intersection, which is zero. Here
   `eq_zero_of_mem_maximal` gives zero Jacobson radical for the star subalgebra `𝔅`,
   `Langlands.Algebra.standardPolynomial_mem_of_rank_le` gives membership in each maximal left
   ideal, and continuity extends the identity to the norm closure `A`.
2. A closed, prime star subalgebra `A` of `H →L[ℂ] H` (`H` nonzero) satisfying a standard
   identity `s_{2k+1}` contains a nonzero projection `p` with `p A p = ℂ p`. The corresponding
   ring-theoretic fact is Kaplansky's theorem that a primitive ring satisfying a polynomial
   identity is finite-dimensional over its centre. Here it is replaced by the elementary
   staircase lemma of `Langlands.Algebra.StandardPolynomial`, combined with the continuous
   functional calculus of Mathlib.
