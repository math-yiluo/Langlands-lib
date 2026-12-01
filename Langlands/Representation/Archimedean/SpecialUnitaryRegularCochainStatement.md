# Regular Vogan–Zuckerman vanishing for `SU(p, q)`: reduction to relative cochains

This module states the vanishing of the relative cochains
`C^i(𝔤, 𝔨; V ⊗ F) = Hom_𝔨(Λ^i(𝔤/𝔨), V ⊗ F)` outside degree `p (n - p)` when the Casimir
operator acts by the same scalar on `V` and on `F`
(`SpecialUnitaryRegularCochainVanishingStatement`), and proves that this statement implies
`SpecialUnitaryRegularVanishingStatement` of the module
`Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement`
(`specialUnitaryRegularVanishing_of_cochainVanishing`). It does not prove the cochain
statement. All declarations are in namespace `Langlands.Archimedean`.

The reduction splits the theorem of Vogan and Zuckerman into its two parts: Wigner's lemma
(proved in the module `Langlands.Representation.Archimedean.WignerLemma`) disposes of the
modules on which the Casimir operator acts by a scalar different from its scalar on `F`, and
the cochain statement covers the modules on which the two scalars agree.

## Source

D. A. Vogan, Jr. and G. J. Zuckerman, *Unitary representations with non-zero cohomology*,
Compositio Math. 53 (1984), 51–90:

- Proposition 5.4 (printed p. 74, with a reference to Borel and Wallach, *Continuous
  cohomology, discrete subgroups, and representations of reductive groups*): for an
  irreducible unitary representation of `G` with Harish-Chandra module `H_K` and a
  finite-dimensional irreducible representation `F`, (b) `H^*(𝔤, 𝔨; H_K ⊗ F) = 0` unless the
  Casimir operator acts by the same scalars in `H_K` and in `F`, and (c) if it does,
  `H^*(𝔤, 𝔨; H_K ⊗ F) ≅ Hom_𝔨(Λ^* 𝔭, H_K ⊗ F)`.
- Theorem 5.5 (printed p. 74) and Theorem 5.6 (printed p. 75), which locate the nonzero
  cohomology; the Markdown page of `SpecialUnitaryRegularCohomologyStatement` explains how
  they give vanishing outside degree `p (n - p)` for `SU(p, n - p)` and regular
  coefficients.

## Conventions

The setting is that of `SpecialUnitaryRegularCohomologyStatement`: `𝔤 = 𝔰𝔩_n(ℂ)`,
`K = specialUnitaryCompact n p = S(U(p) × U(n - p))`, `𝔨 = specialUnitaryCompactLie n p`,
`(ρ, π)` a `(𝔤, K)`-module on `V` (`IsSpecialUnitaryGKModule`), `σ` a representation of
`𝔤` on `F`, and `𝔤` acts on `V ⊗ F` by `lieTensorRepresentation π σ`. The relative cochains
`relativeCochains (lieTensorRepresentation π σ) 𝔨 i` of the module `RelativeLieCohomology`
are the alternating `i`-linear maps `𝔤^i → V ⊗ F` that vanish when an argument lies in `𝔨`
and are `𝔨`-equivariant, that is `Hom_𝔨(Λ^i(𝔤/𝔨), V ⊗ F)`; `𝔤/𝔨` is the `𝔭` of Vogan and
Zuckerman.

The Casimir operator is `slCasimir` of the module
`Langlands.Representation.Archimedean.SpecialLinearCasimir`: the Casimir operator of
`𝔰𝔩_n(ℂ)` for the trace form `tr(XY)`. The Killing form of `𝔰𝔩_n(ℂ)` is `2n` times the trace
form, so for `n ≥ 1` the Killing-form Casimir operator is `1/(2n)` times `slCasimir`, and
"the Casimir operator acts by the same scalar on `V` and on `F`" means the same for either
normalization.

## Statement

`SpecialUnitaryRegularCochainVanishingStatement`: for all `n` and `p ≤ n`, every
`(𝔤, K)`-module `(ρ, π)` of `SU(p, n - p)` on a complex vector space `V` that is
irreducible (`IsIrreducibleGKModule`), admissible (`IsAdmissibleGKModule`) and unitarizable
(`IsSpecialUnitaryUnitarizable`), every irreducible finite-dimensional representation `σ`
of `𝔰𝔩_n(ℂ)` on `F` with `HasRegularHighestWeight n σ`, every `c ∈ ℂ` with
`slCasimir π = c · 1` and `slCasimir σ = c · 1`, and every degree `i ≠ p (n - p)`,
`relativeCochains (lieTensorRepresentation π σ) (specialUnitaryCompactLie n p) i = ⊥`.

The hypotheses on `V` and `F` are those of `SpecialUnitaryRegularVanishingStatement`, with
the additional hypothesis that the two Casimir scalars agree; the conclusion concerns the
cochains, not the cohomology.

How it follows from the source: as on the Markdown page of
`SpecialUnitaryRegularCohomologyStatement`, `V` is the Harish-Chandra module of an
irreducible unitary representation of `SU(p, n - p)`, and `F` is a finite-dimensional
irreducible representation of `SU(p, n - p)`. If the Casimir operator acts by the same
scalar on `V` and on `F`, Proposition 5.4(c) gives `H^i(𝔤, 𝔨; V ⊗ F) ≅ Hom_𝔨(Λ^i 𝔭, V ⊗ F)`
in each degree `i`: the differentials of the complex `Hom_𝔨(Λ^* 𝔭, V ⊗ F)` vanish. By
Theorems 5.5 and 5.6, for `F` of regular highest weight, `H^i(𝔤, 𝔨; V ⊗ F) = 0` for
`i ≠ p (n - p)`, by the argument recalled on the page of
`SpecialUnitaryRegularCohomologyStatement`. Hence `Hom_𝔨(Λ^i(𝔤/𝔨), V ⊗ F) = 0` for
`i ≠ p (n - p)`.

## Other results

- `subsingleton_relativeLieAlgebraCohomology_of_relativeCochains_eq_bot`: for a
  representation `π` of a Lie algebra `L` over a commutative ring, a Lie subalgebra `𝔨` and a
  degree `q`, if `relativeCochains π 𝔨 q = ⊥` then `H^q(L, 𝔨; V)` is zero (`Subsingleton`).
- `eq_zero_or_bijective_of_commute`: on an irreducible `(𝔤, K)`-module
  (`IsIrreducibleGKModule ρ π`, for any group `K` and complex Lie algebra `𝔤`), a linear map
  `T` with `ρ(k) T = T ρ(k)` and `π(X) T = T π(X)` for all `k` and `X` is `0` or bijective.
- `exists_slCasimir_eq_smul_one` (Schur's lemma for the Casimir operator): on an irreducible
  finite-dimensional complex representation `σ` of `𝔰𝔩_n(ℂ)`, `slCasimir σ = c · 1` for some
  `c ∈ ℂ`.
- `slCasimir_commute_specialUnitaryCompact`: for a `(𝔤, K)`-module of `SU(p, n - p)`,
  `ρ(k) Ω_π = Ω_π ρ(k)` for every `k ∈ K`, where `Ω_π = slCasimir π`.
- `specialUnitaryRegularVanishing_of_cochainVanishing`:
  `SpecialUnitaryRegularCochainVanishingStatement → SpecialUnitaryRegularVanishingStatement`.

## Proofs

**`subsingleton_relativeLieAlgebraCohomology_of_relativeCochains_eq_bot`.** The relative
cocycles of degree `q` are relative cochains, hence `0`, so they form a subsingleton, and
`H^q` is a quotient of them (`Submodule.mkQ_surjective`).

**`eq_zero_or_bijective_of_commute`.** The kernel and the range of `T` are stable under every
`ρ(k)` and every `π(X)`, so by irreducibility each is `⊥` or `⊤`. If the kernel is `⊤`, then
`T = 0`. If the kernel is `⊥`, then either the range is `⊥`, so `T = 0`, or it is `⊤`, and `T`
is injective and surjective.

**`exists_slCasimir_eq_smul_one`.** Since `F ≠ 0` is finite-dimensional over `ℂ`, `slCasimir σ`
has an eigenvalue `c` (`Module.End.exists_eigenvalue`). By `slCasimir_commute`, the eigenspace
of `c` is stable under every `σ(X)`; it is nonzero, so by irreducibility it is all of `F`.

**`slCasimir_commute_specialUnitaryCompact`.** For `k ∈ K`, the matrix `k*` is a left inverse
of `k`, and the `(𝔤, K)`-module condition gives `ρ(k) π(X) = π(k X k*) ρ(k)`. Hence
`ρ(k) Ω_π v = ∑_{i,j} π(k P(E_{ij}) k*) π(k P(E_{ji}) k*) ρ(k) v`, which is `Ω_π ρ(k) v` by
`slCasimir_conj` (invariance of the Casimir tensor under conjugation).

**`specialUnitaryRegularVanishing_of_cochainVanishing`.** Take `V`, `F` and `i ≠ p (n - p)`
as in `SpecialUnitaryRegularVanishingStatement`. By `exists_slCasimir_eq_smul_one`,
`slCasimir σ = c · 1` for some `c`. The map `T = slCasimir π - c · 1` commutes with every
`ρ(k)` (`slCasimir_commute_specialUnitaryCompact`) and every `π(X)` (`slCasimir_commute`), so
by `eq_zero_or_bijective_of_commute` it is `0` or bijective.

- If `T = 0`, then `slCasimir π = c · 1`, the cochain statement gives
  `relativeCochains (lieTensorRepresentation π σ) 𝔨 i = ⊥`, and
  `subsingleton_relativeLieAlgebraCohomology_of_relativeCochains_eq_bot` concludes.
- If `T` is bijective, then `Ω_π ⊗ 1 - 1 ⊗ Ω_σ` is bijective on `V ⊗ F`
  (`bijective_casimirDifference` of the module `WignerLemma`), and Wigner's lemma
  `subsingleton_relativeLieAlgebraCohomology_of_bijective`, with the symmetry
  `sum_slCasimir_tmul_symm` and invariance `sum_slCasimir_lie_tmul` of the Casimir tensor,
  shows that `H^i(𝔤, 𝔨; V ⊗ F)` is zero.

The reduction uses neither admissibility, nor unitarity, nor regularity of the highest
weight; these hypotheses are only passed on to the cochain statement.
