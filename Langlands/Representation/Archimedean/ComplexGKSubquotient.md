# Irreducible subquotients of complex `(𝔤, K)`-modules

Lean module: `Langlands.Representation.Archimedean.ComplexGKSubquotient`
(namespace `Langlands.Archimedean`).

Throughout, `K = U(n) = Matrix.unitaryGroup (Fin n) ℂ` and `L = ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ`.
A complex `(𝔤, K)`-module is a pair `(ρ, π)` with `IsComplexGKModule n ρ π`. Its vectors are
`U(n)`-finite, its matrix coefficients `k ↦ ℓ (ρ k v)` are continuous, `π` is the derivative
of `ρ` along curves in `U(n)`, and the covariance identity holds.

## `IsComplexGKModule.exists_lift_gkIntertwiner`

Let `(ρ, π)` be a complex `(𝔤, K)`-module on `V` and `σ` a representation of `U(n)` on `W`.
Let `q : V →ₗ[ℂ] W` be surjective with `q (ρ k x) = σ k (q x)`. Then for every
`ψ ∈ gkIntertwiners σ d τ` there is `T ∈ gkIntertwiners ρ d τ` with `q ∘ₗ T = ψ`.

Proof. This is the Library theorem `exists_lift_intertwiner_of_compact_mul_scalar` of the module
`Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite`. That theorem applies
Maschke's theorem for a compact group. Here the compact group is `U(n)` itself, embedded by
the identity homomorphism, and every scalar factor is `1`. Its finiteness hypothesis takes as
the finite-dimensional stable subspace containing `x` the span `FiniteVectors.orbitSpan ρ x`
of the `U(n)`-orbit of `x`. Its continuity hypothesis is the second clause of
`IsComplexGKModule`. The instance `compactSpace_unitary` makes `U(n)` compact.

## `exists_irreducible_subquotient_lift`

Let `(ρ, π)` be an admissible complex `(𝔤, K)`-module on `V : Type uV`. Let `W < N` be
subspaces with `IsGKSubmodule ρ π W` and `IsGKSubmodule ρ π N`. Then there is a module
`(ρQ, πQ)` on some `Q : Type uV` with the following properties:

1. `IsComplexGKModule n ρQ πQ`, `IsIrreducibleGKModule ρQ πQ` and `IsAdmissibleGKModule ρQ`;
2. if an element `u` of the universal enveloping algebra of `L` acts on all of `V` by a scalar
   `c` (that is, `envelopingAction π u v = c • v`), then it acts on `Q` by the same `c`;
3. for every matrix representation `τ` of `U(n)` and every nonzero `ψ ∈ gkIntertwiners ρQ d τ`,
   there is `T ∈ gkIntertwiners ρ d τ` whose values all lie in `N` and one of whose values lies
   outside `W`.

Proof, as implemented.

* Choose `x₀ ∈ N` with `x₀ ∉ W`. Restrict `(ρ, π)` to `N` (`PlaceComponent.restrictCompact`,
  `PlaceComponent.restrictLie`). By `PlaceComponent.isComplexGKModule_restrict` the restriction
  is a complex `(𝔤, K)`-module. It is admissible by `IsAdmissibleGKModule.of_injective`
  applied to the inclusion `N → V`.
* Let `Y = N ⧸ W'`, where `W' = W ∩ N` is regarded as a subspace of `N`, with the quotient
  actions `Representation.quotient` and `quotientLieAction`. `IsComplexGKModule.of_surjective`
  shows that `Y` is a complex `(𝔤, K)`-module. `IsAdmissibleGKModule.of_surjective` shows that
  it is admissible. The latter theorem uses compactness of `U(n)`, the `U(n)`-finiteness and the
  continuity of matrix coefficients on `N`.
* The image of `x₀` in `Y` is nonzero. By `exists_isIrreducibleGKModule_quotient` there are a
  stable subspace `N''` of `Y` and a stable subspace `S` of `N''` with `N'' ⧸ S` irreducible.
  Take `Q = N'' ⧸ S`. As before, restriction followed by the quotient gives (1).
* For (2), `envelopingAction_intertwine` shows that the actions of `U(L)` commute with the maps
  `N → V` (inclusion), `N → Y` (quotient map), `N'' → Y` (inclusion) and `N'' → Q` (quotient
  map). An element of `Q` is the image of some `y'' ∈ N''`, and `y''` in `Y` is the image of
  some `y ∈ N`. Then `u` acts on `y` by `c`, hence on `y''` and on its image in `Q`.
* For (3), lift `ψ` along the quotient map `N'' → Q` by
  `IsComplexGKModule.exists_lift_gkIntertwiner`. Compose with the inclusion `N'' → Y`, and lift
  again along the quotient map `N → Y`. This gives an intertwiner `T'` into `N`, and `T` is `T'`
  followed by the inclusion `N → V`. If every value of `T` lay in `W`, then `T'` composed with
  `N → Y` would vanish. Then the first lift would vanish, and so would `ψ`.

## Use

The module `Langlands.Representation.Archimedean.ComplexStandardFiniteLengthProof` applies these
results to the complex standard modules.
