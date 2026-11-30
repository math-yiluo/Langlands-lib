# Polynomial identities on compressed group algebras

Module `Langlands.Representation.Unitary.IsotypicPolynomialIdentity` contains three definitions
and one instance, and no other theorem:

- `Langlands.Analysis.isotypicSubspace`;
- `Langlands.Analysis.isotypicSubspace.hasOrthogonalProjection` (instance);
- `Langlands.Analysis.isotypicCompressions`;
- `Langlands.Analysis.HasIsotypicPolynomialIdentities`.

They express, for a group `G` with a subgroup `K`, the polynomial identity that Knapp's proof of
Harish-Chandra's admissibility theorem establishes for the compressions of the group algebra to a
`K`-isotypic subspace.

## Setting and notation from the Library

- A representation of `G` on a complex normed space `E` is a monoid homomorphism
  `π : G →* (E →L[ℂ] E)`.
- `Langlands.Archimedean.intertwiners π K d τ` (module
  `Langlands.Representation.Archimedean.SmoothVectors`), for a subgroup `K` of `G` and a matrix
  representation `τ : K →* Matrix (Fin d) (Fin d) ℂ`, is the space of linear maps
  `T : (Fin d → ℂ) →ₗ[ℂ] E` with `T (τ k *ᵥ x) = π k (T x)` for all `k ∈ K` and `x ∈ ℂ^d`.
- `Langlands.Algebra.standardPolynomial x` (module `Langlands.Algebra.StandardPolynomial`), for
  `x : Fin r → R` in a ring `R`, is the standard polynomial
  `s_r(x_0, …, x_{r-1}) = ∑_σ sign(σ) x_{σ 0} ⋯ x_{σ (r-1)}`, the sum over all permutations of
  `Fin r`.
- For a submodule `U` of a Hilbert space with an orthogonal projection, `U.starProjection` is the
  orthogonal projection onto `U` as an operator on the whole space (Mathlib).
- `NonUnitalStarAlgebra.adjoin ℂ S` is the smallest set of bounded operators containing `S` and
  closed under addition, multiplication (composition), complex scalar multiplication and
  adjoints (Mathlib); it contains no identity unless one is generated.

## The isotypic subspace and the compressions

Let `G` be a group, `E` a complex inner product space, `π : G →* (E →L[ℂ] E)`, `K` a subgroup of
`G`, `d : ℕ` and `τ : K →* Matrix (Fin d) (Fin d) ℂ`.

- `isotypicSubspace π K d τ` is the topological closure of the sum, over all `K`-intertwiners
  `T ∈ intertwiners π K d τ`, of the ranges `T(ℂ^d)`. When `τ` is irreducible and unitary and `π`
  is a unitary representation, this is the closed `τ`-isotypic subspace: the closure of the sum of
  all `K`-invariant subspaces of `E` on which `K` acts by a representation equivalent to `τ`.
- When `E` is complete, the instance `isotypicSubspace.hasOrthogonalProjection` records that this
  closed subspace has an orthogonal projection; write `E_τ` for
  `(isotypicSubspace π K d τ).starProjection`.

Now let `G` also carry a measurable structure, `μ` a measure on `G` and `E` a complex Hilbert
space. `isotypicCompressions μ π K d τ` is the set of operators `E_τ ∘L A ∘L E_τ` such that, for
some `μ`-integrable `f : G → ℂ`, the bounded operator `A` satisfies

> `A x = ∫ f(g) • π(g) x dμ(g)` for every `x ∈ E` (Bochner integral).

When the orbit maps `g ↦ π g x` are strongly measurable and `‖π g x‖ = ‖x‖`, the integrand is
integrable for every `x` and `A` is the integrated operator `π(f)`
(`Langlands.Analysis.integratedIsometricAction`, module
`Langlands.Representation.Unitary.IntegratedOperator`), so the set consists of the compressions
`E_τ π(f) E_τ`. This holds for unitary representations with continuous orbit maps of a second
countable group with its Borel σ-algebra, the setting in which the definitions are used.

## Isotypic polynomial identities

For a topological group `G` with a measurable structure, a measure `μ` and a subgroup `K`,
`HasIsotypicPolynomialIdentities.{uE} μ K` says:

> for every `d : ℕ` and every `τ : K →* Matrix (Fin d) (Fin d) ℂ` such that
> 1. `τ` is continuous (subspace topology on `K`, entrywise topology on matrices),
> 2. every `τ k` is a unitary matrix (`τ k ∈ Matrix.unitaryGroup (Fin d) ℂ`), and
> 3. the only subspaces `W` of `ℂ^d` with `τ k *ᵥ x ∈ W` for all `k ∈ K`, `x ∈ W` are `⊥` and `⊤`,
>
> there is `r : ℕ` such that for every complex Hilbert space `E : Type uE` and every
> `π : G →* (E →L[ℂ] E)` with
> 4. `⟪π g x, π g y⟫ = ⟪x, y⟫` for all `g`, `x`, `y`, and
> 5. continuous orbit maps `g ↦ π g x` for every `x`,
>
> the standard polynomial vanishes, `standardPolynomial x = 0`, for every `x : Fin r → (E →L[ℂ] E)`
> whose entries lie in `NonUnitalStarAlgebra.adjoin ℂ (isotypicCompressions μ π K d τ)`.

Conditions 1–3 say that `τ` is an irreducible unitary representation of `K`, written in an
orthonormal basis; conditions 4 and 5 say that `π` is a strongly continuous unitary
representation of `G`. The degree `r` depends on `τ` only, not on `π`. The universe parameter
`uE` is the universe of the Hilbert spaces.

## Remarks on the formalization

- For `d = 0`, condition 3 holds trivially, the isotypic subspace is `⊥`, every compression is
  `0`, and any `r ≥ 1` works; the case is harmless.
- When the compressions are the operators `E_τ π(f) E_τ` and `E_τ = π(ψ)` for a finite measure
  `ψ` on `K` (as in Knapp's proof, for compact `K` and a Haar measure `μ`), products and adjoints
  of compressions are again compressions, so the generated star algebra is the set of
  compressions itself. The definition asks for the identity on the generated algebra so that it
  does not depend on this fact.
- Knapp works with continuous compactly supported `f`. Since `‖π(f)‖ ≤ ‖f‖₁`, continuous compactly
  supported functions are dense in `L¹(μ)` for a Haar measure `μ` on a locally compact group, and
  `s_r` is continuous, the identity on the star algebra generated by those compressions implies
  the identity on the star algebra generated by the compressions with integrable `f`.

## Provenance

The definitions are derived from the proof of Knapp, Theorem 8.1. There, for a linear connected
reductive group `G` with maximal compact subgroup `K`, an irreducible representation `τ` of `K` of
dimension `d` and character `χ`, and `ψ = d χ̄`, step (3) shows that the convolution algebra
`ψ *_K C_com(G) *_K ψ` satisfies the identity `s_r = 0` with `r = r(d²)` (formula (8.6)), where
`r(n)` is the least integer for which `s_r` vanishes identically on `n × n` matrices. Step (4)
begins: for a unitary representation `π` of `G`, `π(ψ)` is the orthogonal projection `E` onto the
`τ`-isotypic subspace, "hence (3) implies that (8.6) holds in the algebra `Eπ(C_com(G))E` with
`r = r(d²)`". `HasIsotypicPolynomialIdentities μ K` is this conclusion for every `τ`, with the
degree independent of `π`, in the form explained in the remarks above. Knapp uses it, together
with the density of `π(C_com(G))` in the bounded operators for irreducible `π`, to bound the
multiplicity of `τ` in irreducible unitary representations by `dim τ`.

Source:

- A. W. Knapp, *Representation theory of semisimple groups: an overview based on examples*,
  Princeton Mathematical Series 36 (1986), registered
  `knapp-1986-representation-theory-semisimple-groups`.
  - Chapter VIII §2, Theorem 8.1 and the standard polynomial identity (8.6) (printed p. 205,
    PDF p. 219).
  - Proof of Theorem 8.1, steps (1)–(4) (printed pp. 206–207, PDF pp. 220–221).
