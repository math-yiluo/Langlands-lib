# Statement: the `κ`-twisted van Dijk formula for normalized product inductions

Module `Langlands.BaseChange.KappaVanDijkStatement`. It states
`KappaVanDijkStatement.{u, uV}` and supplies no proof.

## Source

- Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew.
  Math. 645 (2010), 3.7, printed pp. 58–59 (source ID
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`): the proof of the
  Proposition of 3.7 starts from formula (*), the twisted character of
  `π = i^G_P(π₁ ⊗ ⋯ ⊗ π_t)` for the operator `A` of 3.5 attached to operators `A_i` of
  `κπ_i` on `π_i`. Henniart–Lemaire obtain (*) from Henniart–Herb (1995), §4.6, Lemma 2,
  and describe it as the twisted variant of van Dijk's formula (**) (van Dijk, *Computation of
  certain induced characters of p-adic groups*, Math. Ann. 199 (1972), Theorem 3; Clozel,
  *Théorème d'Atiyah–Bott pour les variétés p-adiques et caractères des groupes réductifs*,
  Mém. SMF 15 (1984), Theorem 2), proved as in Rogawski, *Trace Paley–Wiener theorem in the
  twisted case*, Trans. AMS 309 (1988), Proposition 7.4, where the twist is an automorphism of
  the group instead of a character.
- The formula stated here is the identity of distributions behind (*), before the passage to
  character functions: it is the analogue, for the twist by `κ ∘ det`, of the twisted van Dijk
  formula of Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.4.5 (2), printed p. 86, stated in the
  Library as `TwistedVanDijkStatement`. The twisted constant term of II.4.5,
  `φ^{P,σ}(m) = δ_P(m)^{1/2} ∫_U ∫_K φ(k⁻¹ m u σ(k)) dk du`, becomes
  `δ_P(m)^{1/2} ∫_U ∫_K φ(k⁻¹ m u k) κ(det k) dk du`.

## The statement

The statement quantifies over a nonarchimedean local field `F` (universe `u`), a rank `n`, a
block shape `B` of `n`, block representations `π i` of `GL_{n_i}(F)` on spaces `V i`
(universe `uV`), admissible, a continuous character `κ : Fˣ → Circle`, and operators
`A i : V i → V i` with `IsKappaIntertwiner κ (π i) (A i)`: `A i ≠ 0` and
`π_i(g) ∘ A_i = κ(det g) A_i ∘ π_i(g)` for all `g`. No irreducibility, characteristic,
order of `κ` or ramification hypothesis is made.

Write `G = GL_n(F)`, `M = B.Levi F`, `U = B.unipotentSubgroup F` (the block upper unipotent
radical of the standard parabolic `P`, a subgroup of `G`) and `K = GL_n(𝒪_F)`
(`GeneralLinearGroup.integralSubgroup (Fin n)` of the valuation ring). `G` and `M` carry their
Borel σ-algebras; `U` and `K` carry the subspace σ-algebras. The measures are those of
`TwistedVanDijkStatement`:

- `μG` is a Haar measure on `G` with `μG K = 1`;
- `μM` is a Haar measure on `M` giving volume one to `M(𝒪_F)`, the block tuples with every
  block in `GL_{n_i}(𝒪_F)`;
- `μU` is a Haar measure on `U` giving volume one to `U(𝒪_F) = U ∩ K`;
- `μK` is the Haar probability measure on `K`.

Let `φ` be a test function on `G` and `ψ` a test function on `M` with

`ψ(x) = δ_P(x)^{1/2} ∫_U ∫_K φ(k⁻¹ x u k) κ(det k) dk du`

for every `x ∈ M`, where `x` is included in `G` by `B.leviEmbedding F` and `δ_P^{1/2}` is
`(LocalFieldData.ofInstances F).leviHalfModulus B`. Then

`twistedDistribution μG (i(π)) A φ = twistedDistribution μM (π₁ ⊗ ⋯ ⊗ π_r) (A₁ ⊗ ⋯ ⊗ A_r) ψ`,

where `i(π) = (LocalFieldData.ofInstances F).normalizedProductInduced B π`,
`A = inducedKappaIntertwiner B κ hκ π A hA` is the operator
`A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` of Henniart–Lemaire (2010), 3.5, the Levi
representation is `B.blockTensor π` and its operator is `leviTensorOperator B A`. The
Library's `twistedDistribution μ ρ hρ T f` is the finite-rank trace of `ρ(f) ∘ T`.

## Relation to the source

- Formula (*) of Henniart–Lemaire is an identity of character functions on the regular
  elements of the Levi subgroup. It follows from the identity of distributions stated here
  together with the descent of `κ`-orbital integrals from `G` to `M`, as (**) follows from
  van Dijk's formula; the statement keeps the distributional form, which needs neither the
  local integrability of twisted characters nor irreducibility of `i(π)`.
- The weight `κ(det k)` comes from the kernel computation, in which every trace is taken of
  a finite-rank operator `ρ(Φ)` integrated against a test function `Φ` on `M`, never of a
  single `ρ(m)`. Write `ρ = π₁ ⊗ ⋯ ⊗ π_r` and `A_M = A₁ ⊗ ⋯ ⊗ A_r`. Realize `i(π)` on
  functions with `f(m u g) = δ_P(m)^{1/2} ρ(m) f(g)`, restricted to `K`, and use
  `dg = dm du dk` for `g = m u k`. Since `det u = 1` and `κ(det m) A_M ρ(m) = ρ(m) A_M`, for
  `k₁ ∈ K`

  `(i(π)(φ) A f)(k₁) = ∫_K ρ(Φ_{k₁,k₂}) A_M f(k₂) dk₂`,
  `Φ_{k₁,k₂}(m) = κ(det k₂) δ_P(m)^{1/2} ∫_U φ(k₁⁻¹ m u k₂) du`,

  where each `Φ_{k₁,k₂}` is a test function on `M`, so `ρ(Φ_{k₁,k₂})` has finite rank. Choose
  an open subgroup `K'` of `K` on which `κ ∘ det` is trivial and under which `φ` is invariant
  on both sides; then `Φ_{k₁,k₂}` depends only on the cosets `k₁K'` and `k₂K'`. The range of
  `i(π)(φ) ∘ A` lies in the space of `K'`-fixed vectors, which is finite-dimensional by
  admissibility, and on that space the operator factors through the evaluation
  `f ↦ (f(k_x))_{x ∈ K/K'}` at coset representatives. Exchanging the two factors gives the
  block operator on `⊕_{x ∈ K/K'} V_ρ` with entries `μK(K') ρ(Φ_{k_x,k_y}) A_M`, each of finite
  rank, and its trace is the sum of the traces of the diagonal entries:
  `tr(ρ(∑_x μK(K') Φ_{k_x,k_x}) ∘ A_M)`. Finally
  `∑_x μK(K') Φ_{k_x,k_x}(m) = ∫_K Φ_{k,k}(m) dk = ψ(m)` (exchanging the integrals over `K`
  and `U`, whose integrand is continuous with compact support), so the trace is
  `tr(ρ(ψ) ∘ A_M)`, the right side of the statement. The Library's proof of
  `TwistedVanDijkStatement` follows the same steps with the twist by `σ`. With `κ = 1` and
  identity operators the formula is van Dijk's.
- The statement does not construct the constant term: it applies to every test function on
  `M` with the stated values. The integral is an iterated Bochner integral, first over `K`, then
  over `U`; the integrand is continuous with compact support.
- Henniart–Lemaire (2010), 3.4, induce from the lower block-triangular parabolic; the
  statement uses the upper one, as `normalizedProductInduced` does.
- The modulus `δ_P` is the Library's `leviModulus`
  (`∏_{i<j} |det m_i|^{n_j} / |det m_j|^{n_i}`), and `leviHalfModulus` is its square root.
