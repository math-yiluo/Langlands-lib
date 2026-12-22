# Finiteness of Galois cohomology of inner forms over local fields

Sources:

- J.-P. Serre, *Galois Cohomology*, Springer, 1997 (source id `serre-1997-galois-cohomology`,
  SHA-256 `343aafc5fe7ebb6605effc6f6e09338f622bb977325e8cdd166152cbd6eb7cf2`): Chapter III,
  §4.3, Theorem 4, printed p. 144 (PDF p. 150): for a field `k` of type (F) and a linear
  algebraic group `L` over `k`, the set `H¹(k, L)` is finite. Fields of type (F) are defined in
  §4.2, printed p. 143 (PDF p. 149); finite extensions of `ℚ_p`, `ℝ` and `ℂ` are of type (F).
  Twisting by a cocycle is Chapter I, §5.3, printed pp. 46–49 (PDF pp. 54–57).
- V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press, 1994
  (source id `platonov-rapinchuk-1994-algebraic-groups-number-theory`, SHA-256
  `c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`): §6.4, Theorem 6.14,
  printed p. 316 (PDF p. 326): `H¹(K, G)` is finite for an algebraic group `G` over a local
  field `K` (of characteristic `0`).

This file states the theorem and does not prove it.

## Statement

`Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement` quantifies over:

- fields `F` and `K` with `K` a separable closure of `F`, and `F` either a nonarchimedean local
  field of characteristic `0` (a finite extension of `ℚ_p`), or ring-isomorphic to `ℝ` or to
  `ℂ`; write `Γ = K ≃ₐ[F] K`;
- group schemes `G` and `Z` over `F`, with `G → Spec F` affine and locally of finite type (an
  affine algebraic group, smooth since the characteristic is `0`), and a central homomorphism
  `z : Z → G` (`IsCentral z`);
- a locally constant map `c : Γ → G(K)` whose defect `c(στ)⁻¹ c(σ) σ(c(τ))` is, for all
  `σ, τ ∈ Γ`, the image under `z` of a `K`-point of `Z`.

Its conclusion: there are finitely many functions `r 0, …, r (n - 1) : Γ → G(K)` such that every
locally constant `b : Γ → G(K)` with

`b(στ) = b(σ) · c(σ) σ(b(τ)) c(σ)⁻¹`  for all `σ, τ`

satisfies, for some `i` and some `g ∈ G(K)`,

`b(σ) = g⁻¹ · r i (σ) · c(σ) σ(g) c(σ)⁻¹`  for all `σ`.

## Relation to the sources

Because the defect of `c` is central, the image of `c` in `G(K)` modulo the image of `Z(K)` is a
continuous `1`-cocycle of `Γ` with values in the group of inner automorphisms of `G_K`, so it
defines an inner form `G'` of `G` over `F` (Serre I.5.3), an affine algebraic group whose
`K`-points are `G(K)` with the twisted Galois action `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹`. The displayed
cocycle condition says that `b` is a continuous (locally constant, `G(K)` being discrete)
`1`-cocycle of `Γ` in `G'(K)`, and the displayed equivalence is the cohomology relation
`b ∼ g⁻¹ b (σ ⋆ g)`. The conclusion is therefore that `H¹(F, G')` is finite, which is Serre's
Theorem 4 (resp. Platonov–Rapinchuk, Theorem 6.14) for the linear algebraic group `G'`.

The statement is formulated with `G`, `Z` and `c` rather than with an `F`-group scheme `G'`, so
that it applies directly to Galois actions twisted by a map `c` with central defect, as they
arise for rigid cocycles (`Langlands.Endoscopy.Rigid.RigidH1FiniteReductionStatement`); the
functions `r i` need not themselves be cocycles. The
local-field hypothesis is the disjunction underlying
`Langlands.Endoscopy.Rigid.IsLocalInvariant`. For `F ≅ ℂ` the group `Γ` is trivial and the
statement is immediate.
