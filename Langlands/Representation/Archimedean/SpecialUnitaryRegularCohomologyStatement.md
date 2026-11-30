# Cohomology of unitary `(𝔤, K)`-modules of `SU(p, q)` with regular coefficients

This module states the theorem of Vogan and Zuckerman for regular coefficients on the
groups `SU(p, n - p)`: the relative Lie algebra cohomology of an irreducible unitarizable
`(𝔤, K)`-module twisted by an irreducible finite-dimensional representation of regular
highest weight vanishes outside the degree `p (n - p)`. It does not prove the statement.
All declarations are in namespace `Langlands.Archimedean`.

Source: D. A. Vogan, Jr. and G. J. Zuckerman, *Unitary representations with non-zero
cohomology*, Compositio Math. 53 (1984), 51–90, for a real connected semisimple Lie group
`G` with finite centre (§1, printed p. 51): Proposition 5.4 (printed p. 74, continuous
cohomology of a unitary representation is the `(𝔤, K)`-cohomology of its Harish-Chandra
module), Theorem 5.5 (printed p. 74) and Theorem 5.6 (printed p. 75).

Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), printed p. 658, uses this theorem of Vogan and Zuckerman for
coefficients of regular highest weight to obtain the vanishing of
`H^i(𝔤, K_∞; π_∞ ⊗ ξ)` for `i ≠ dim S_K`. His group is a group of unitary similitudes,
and the kernel `G_0` of its similitude character is isomorphic over `ℝ` to a product
`∏_j U(n(i), n(i'))` of unitary groups with `n(i) + n(i') = n`, one for each real place
`j` of the totally real field (printed pp. 654–655). In Harris's setting exactly one factor
is noncompact, of signature `(n - 1, 1)`, and `dim S_K = n - 1`; this specialization is the
case `p = n - 1` of the statement below, whose degree `p (n - p)` is then `n - 1`.

## Conventions

The group `SU(p, q)`, `q = n - p`, is the group of complex `n × n` matrices of
determinant one preserving the Hermitian form `J = diag(1, …, 1, -1, …, -1)` with `p`
entries `1`; `J` is the Library's `Langlands.Shimura.signatureMatrix n p`
(`Langlands/Shimura/Unitary/Signature`). `SU(p, q)` is connected, semisimple for `n ≥ 2`,
and has finite centre, as Vogan and Zuckerman require. Its real Lie algebra is
`𝔰𝔲(p, q) = {X | X* J + J X = 0, tr X = 0}`, whose complexification is `𝔰𝔩_n(ℂ)`
(Mathlib's `LieAlgebra.SpecialLinear.sl (Fin n) ℂ`). A unitary `g` satisfies `g* J g = J`
exactly when `g J = J g`, so the maximal compact subgroup `SU(p, q) ∩ U(n)` is
`K = S(U(p) × U(q))`, and the complexified Lie algebra of `K` is
`𝔨 = {X ∈ 𝔰𝔩_n(ℂ) | X J = J X}`. Since `K` is connected, the `(𝔤, K)`-cohomology of
Vogan and Zuckerman is the relative Lie algebra cohomology `H^*(𝔤, 𝔨; ·)` of the module
`RelativeLieCohomology`.

## Definitions

- `specialUnitaryCompact n p`: `K = S(U(p) × U(n - p))`, the subgroup of Mathlib's
  `Matrix.specialUnitaryGroup (Fin n) ℂ` of matrices commuting with `J`.
- `specialUnitaryCompactLie n p`: `𝔨`, the Lie subalgebra of `𝔰𝔩_n(ℂ)` of matrices
  commuting with `J`.
- `IsSpecialUnitaryGKModule n p ρ π`: a representation `ρ` of `K` and a representation
  `π` of `𝔰𝔩_n(ℂ)` on a complex vector space `V` form a `(𝔤, K)`-module, in the locally
  `K`-finite form of the Library's `IsComplexGKModule`: every vector is `K`-finite (its
  `K`-orbit spans a finite-dimensional subspace); `k ↦ ℓ(ρ(k) v)` is continuous for every
  vector `v` and linear functional `ℓ`; along every curve `γ` in `K` with `γ(0) = 1` whose
  matrix entries are differentiable at `0` with derivative matrix `X ∈ 𝔰𝔩_n(ℂ)`,
  `t ↦ ℓ(ρ(γ(t)) v)` has derivative `ℓ(π(X) v)` at `0`; and `ρ(k) π(X) = π(k X k*) ρ(k)`
  for `k ∈ K`. Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
  Definition 4.4.6 (printed pp. 115–116), asks in addition that `V` be a countable direct
  sum of finite-dimensional `K`-invariant subspaces; countability is not imposed here, so
  for instance an uncountable direct sum of trivial modules satisfies the definition. The
  difference does not matter for the statement below, whose modules are irreducible: if
  `W` is the finite-dimensional span of the `K`-orbit of a nonzero vector and `U_m` the
  elements of degree at most `m` of the enveloping algebra, the spaces `π(U_m) W` are
  finite-dimensional and `K`-stable, and their union is a nonzero `(𝔤, K)`-submodule, hence
  all of `V`; so `V` has countable dimension and, `K` being compact, is a countable direct
  sum of finite-dimensional `K`-invariant subspaces.
- `IsSpecialUnitaryUnitarizable n p ρ π`: there is a positive definite Hermitian form on
  `V` invariant under `K` (the Library's `Langlands.InvariantPositiveForm ρ`) for which
  `π(X)` is skew-Hermitian for every `X ∈ 𝔰𝔩_n(ℂ)` with `X* J + J X = 0`, that is, for
  every `X ∈ 𝔰𝔲(p, q)`. This is infinitesimal unitarity (Knapp–Vogan 1995, (0.5)); an
  irreducible admissible `(𝔤, K)`-module with this property is the Harish-Chandra module of
  an irreducible unitary representation of `SU(p, q)`.
- `IsIrreducibleLieRepresentation σ`: a representation `σ` of a complex Lie algebra on `F`
  is irreducible: `F ≠ 0` and the only subspaces stable under every `σ(X)` are `0` and `F`.
- `HasRegularHighestWeight n σ`: the representation `σ` of `𝔰𝔩_n(ℂ)` has a nonzero vector
  `v` killed by every strictly upper triangular matrix, on which every trace-zero diagonal
  matrix `diag(x₀, …, x_{n-1})` acts by the scalar `∑_k μ_k x_k`, for a strictly
  decreasing `μ : Fin n → ℤ`. For irreducible finite-dimensional `σ`, `v` is a highest
  weight vector for the upper triangular Borel subalgebra and its weight `λ` satisfies
  `λ(E_kk - E_ll) = μ_k - μ_l > 0` for `k < l`: the highest weight is regular (strictly
  dominant). Every irreducible finite-dimensional representation of regular highest
  weight has such a `μ`, unique up to an additive constant.

## Statement

`SpecialUnitaryRegularVanishingStatement`: for all `n` and `p ≤ n`, every `(𝔤, K)`-module
`(ρ, π)` of `SU(p, n - p)` on a complex vector space `V` that is irreducible
(`IsIrreducibleGKModule`), admissible (`IsAdmissibleGKModule`) and unitarizable, every
irreducible finite-dimensional representation `σ` of `𝔰𝔩_n(ℂ)` on `F` with
`HasRegularHighestWeight n σ`, and every degree `i ≠ p (n - p)`, the relative cohomology
`H^i(𝔤, 𝔨; V ⊗ F)` (`relativeLieAlgebraCohomology (lieTensorRepresentation π σ)
(specialUnitaryCompactLie n p) i`) is zero (`Subsingleton`).

How it follows from the source: Vogan and Zuckerman's relative Lie algebra cohomology
(Definition 3.1, printed p. 63, after Borel–Wallach, Chapter I) is the cohomology of the
complex `Hom_𝔨(Λ^* 𝔭, X)`, `𝔭 = 𝔤/𝔨`, which is `H^*(𝔤, 𝔨; X)` of
`RelativeLieCohomology`. Let `H` be the irreducible unitary representation of `SU(p, q)`
with Harish-Chandra module `V`, and regard `F` as a representation of `SU(p, q)` by
integrating `σ` to the simply connected group `SL_n(ℂ)`. If `H^*(𝔤, 𝔨; V ⊗ F) ≠ 0`, then `H^*_ct(SU(p, q), H ⊗ F)`
is nonzero (Proposition 5.4(a)) and Theorem 5.6 gives a
`θ`-stable parabolic subalgebra `𝔮 = 𝔩 + 𝔲` with `V ≅ A_𝔮(λ)` and `F/𝔲F` a
one-dimensional representation of `𝔩`. Its weight is an extreme weight of `F` (the lowest
weight for a positive system containing the roots of `𝔲`, which raise weights), hence
regular; a one-dimensional representation of `𝔩` kills the coroots of `𝔩`, so `𝔩` has no
roots and is a Cartan subalgebra. In the construction of Vogan and Zuckerman `𝔩` contains
a Cartan subalgebra of `𝔨`, which is a Cartan subalgebra of `𝔤` since `SU(p, q)` has a
compact Cartan subgroup; so `𝔩 = 𝔥` is that compact Cartan subalgebra, `𝔩 ⊂ 𝔨` and
`𝔩 ∩ 𝔭 = 0`. Theorem 5.5, for `F` of lowest weight `−γ ∈ 𝔥*` with respect to
`Δ^+(𝔤, 𝔥)`, gives `H^i(𝔤, 𝔨; A_𝔮(λ) ⊗ F) ≅ Hom_{𝔩 ∩ 𝔨}(Λ^{i - R}(𝔩 ∩ 𝔭), ℂ)` if
`γ = λ|_𝔥` and `0` otherwise, where `R = dim(𝔲 ∩ 𝔭)`; since `𝔩 ∩ 𝔭 = 0`, this is nonzero
only for `i = R`. The `2pq` noncompact roots come in pairs `± β` and `𝔲` is
spanned by the root vectors of a positive system, so `R = pq`. The case `p = 0` or `p = n`
is the compact group `SU(n)`: there `𝔨 = 𝔤`, the relative cochains of positive degree are
zero and the statement holds trivially in positive degree.
