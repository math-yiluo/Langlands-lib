# The nilradical quotient of a finitely generated admissible module

`CasselmanNilradicalQuotientStatement` concerns a linear real reductive group of
inner type, a minimal parabolic pair `P` with nilradical `𝔫`, and a nonzero
admissible `(𝔤_ℂ, K)`-module `X` finitely generated over `U(𝔤_ℂ)`. It asserts
two things about the subspace `𝔫_ℂ X`, written `X.nilradicalPower P 1` (see
`ComplexNilradical`):

* the quotient `X ⧸ 𝔫_ℂ X` is finite-dimensional;
* `𝔫_ℂ X` is a proper subspace, so the quotient is nonzero.

Source — Nolan R. Wallach, *Real Reductive Groups I*, Academic Press, 1988.

* Finite-dimensionality follows from Corollary 3.7.2, p. 96 (Osborne's lemma,
  `OsborneFiniteGenerationStatement`): `X` is finitely generated over `U(𝔫_ℂ)`,
  so the images of finitely many generators span `X ⧸ 𝔫_ℂ X`.
* Nonvanishing is Casselman's theorem, Theorem 3.8.3, pp. 98–100: a finitely
  generated `(𝔤, K)`-module `V` with `V = 𝔫 V` is zero. Wallach's proof argues
  by induction on the real rank of `[𝔤, 𝔤]`, and first reduces to an
  irreducible module for a connected semisimple group.
  - Passage to the opposite nilradical (p. 98). By 2.1.10 some `k ∈ K` has
    `θ𝔫 = Ad(k)𝔫`, so `V = 𝔫̄ V` for `𝔫̄ = θ𝔫`. For each simple root `α` and
    `F = Δ₀ ∖ {α}`, put `𝔫̄_F = θ𝔫_F`. Corollary 3.7.2 makes `V / 𝔫̄_F V`
    finitely generated over `U(𝔫̄ ∩ 𝔪_F)`, and the inductive hypothesis for
    the Levi factor `M_F` of `P_F` shows that it vanishes, since otherwise
    `V / 𝔫̄ V` would be nonzero. This is equation (1): `V = 𝔫̄_F V`.
  - Globalization (pp. 98–99). By the subquotient theorem 3.5.6, `V` is a
    subquotient of a principal series. Theorem 3.4.9 and Proposition 1.6.6
    globalize it to an admissible representation `(π, H)` of `G` with
    `H_K ≅ V`.
  - Decay (p. 99). Lemma 3.8.1 gives the bound (2) on matrix coefficients over
    `Cl(A⁺)`. The weights of `𝔞` on `𝔫̄_F` are `−Σ n_β β` with `n_β ∈ ℕ` and
    `n_α ≥ 1`, so each weight `γ` has `a^γ ≤ a^{−α}` on `Cl(A⁺)` (3).
    Writing `v` as a sum of elements of `𝔫̄_F V` by (1) and iterating gives
    the rapid decay (4)–(6) of the matrix coefficients of `V` on
    `K Cl(A⁺) K`.
  - Contradiction (p. 100). Lemma 2.4.2, the Cartan integration formula,
    together with Lemma 3.8.1 and (6), makes the pairing of the matrix
    coefficients of `V` with those of the principal series `π_μ` holomorphic
    in `μ ∈ (𝔞_ℂ)*`. For `μ ∈ i𝔞*` the representation `π_μ` is unitary, and a
    nonzero pairing would embed `V` in it by the argument of 1.3.3. Lemma 3.8.2
    (Frobenius reciprocity: such an embedding gives a nonzero
    `P`-map out of `V / 𝔫 V`) rules this out because `V = 𝔫 V`. So the
    holomorphic pairing vanishes identically, which forces the matrix
    coefficients of `V` to vanish and hence `V = 0`.

Wallach's theorem needs neither admissibility nor inner type. Both hypotheses
here only restrict the statement.

The statement is one of the inputs that the algebraic subrepresentation theorem
`AlgebraicMinimalPrincipalSeriesSubrepresentationStatement` (S5.3a of the
[real reductive groups design note](../../../notes/representation/real-reductive-groups-design.md))
is reduced to. The nonzero finite-dimensional quotient `X ⧸ 𝔫_ℂ X` carries
commuting actions of `M` and `𝔞`, and an irreducible quotient of it supplies
the inducing data.
