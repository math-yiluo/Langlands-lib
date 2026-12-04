# Stable subspaces of automorphic forms on `GG` are `(𝔤, K_∞)`-modules

Let `D : CentralSimpleUnitaryData E K A n` be central simple algebra data
with Harris signature charts `C`, let `GG` be its similitude group, and let
`𝒜(GG) = D.automorphicForms C` be the space of automorphic forms on
`GG(ℝ) × GG(𝔸_f)` (`Langlands.Shimura.Unitary.SimilitudeAutomorphicForms`).
On `𝒜(GG)` act Kottwitz's group `K_∞ = D.archimedeanCentralizer C` by right
translation (`D.automorphicKAction C`) and the complexified Lie algebra
`𝔤_ℂ = D.complexLieAlgebra` by right derivatives (`D.automorphicLie C`).

This module proves that every subspace of `𝒜(GG)` stable under both actions,
with the restricted actions, satisfies the conditions `IsGKModule` of a
`(𝔤, K_∞)`-module for the pair data `D.archimedeanPair C`
(`Langlands.Shimura.Unitary.SimilitudeHarishChandraPair`). This is the
standard fact that `K_∞`-finite smooth functions on `GG(ℝ)` form a
`(𝔤, K_∞)`-module (Borel–Jacquet, *Automorphic forms and automorphic
representations*, Corvallis 1979, §4); the proof below checks the Library's form of the
definition, in which continuity and differentiability are tested against
every linear form, continuous or not.

## Statements

Point evaluations, for a type `X`, a complex vector space `M`, an injective
linear map `ev : M →ₗ[ℂ] (X → ℂ)` and a finite-dimensional subspace `S ≤ M`:

* `exists_finset_apply_eq_zero ev hev S`: there is a finite set `t ⊆ X` such
  that every `f ∈ S` with `ev f x = 0` for all `x ∈ t` is zero.
* `finsetEvaluation ev t : M →ₗ[ℂ] (t → ℂ)` is evaluation at the points of
  `t`, and `exists_finset_linearMap_eq ev hev S ℓ` writes every linear form
  `ℓ` on `M`, restricted to `S`, as `L ∘ finsetEvaluation ev t` for a finite
  `t` and a linear form `L` on `ℂ^t`.

In the namespace `Langlands.Shimura.CentralSimpleUnitaryData`:

* `hasDerivAt_mul_of_tangent hf g hγ0 X hγ`: let `f` be smooth on `GG(ℝ)`
  (`IsSmoothReal`), `g ∈ GG(ℝ)`, and `γ : ℝ → GG(ℝ)` a curve with
  `γ(0) = 1` such that for every real linear form `ℓ` on `ℝ ⊗_ℚ A` the
  function `t ↦ ℓ(γ(t))` (on the algebra coordinate of `γ(t)`) has
  derivative `ℓ(X)` at `0`, for some `X ∈ D.realLieAlgebra`. Then
  `t ↦ f(g γ(t))` has derivative `(R_X f)(g) = D.rightDerivative C X f g`
  at `0`.
* `automorphicEvaluation` is the inclusion of `𝒜(GG)` into the functions on
  `GG(ℝ) × GG(𝔸_f)`; it is injective (`automorphicEvaluation_injective`).
* `automorphicKAction_apply_coe` and `automorphicLie_one_tmul_apply_coe`:
  `(k · φ)(x, h) = φ(x k, h)` and `((1 ⊗ X) · φ)(x, h)` is the right
  derivative of `y ↦ φ(y, h)` along `X` at `x`.
* `isFiniteVector_automorphicKAction φ`: every automorphic form is a finite
  vector for the `K_∞`-action on `𝒜(GG)`, that is, its `K_∞`-translates span
  a finite-dimensional subspace of `𝒜(GG)`.
* `continuous_automorphicKAction_apply φ p`: for each point `p` the function
  `k ↦ (k · φ)(p)` on `K_∞` is continuous.
* `isGKModule_restrict hW`: if `W ≤ 𝒜(GG)` satisfies
  `PlaceComponent.IsStable (D.automorphicKAction C) (D.automorphicLie C) W`,
  then
  `(D.archimedeanPair C).IsGKModule (PlaceComponent.restrictCompact hW)
  (PlaceComponent.restrictLie hW)`: every vector of `W` is `K_∞`-finite in
  `W`; for every `v ∈ W` and every linear form `ℓ` on `W`, `k ↦ ℓ(k · v)` is
  continuous; along every tangent curve `γ` of `D.archimedeanPair C` with
  tangent vector `x`, `t ↦ ℓ(γ(t) · v)` has derivative `ℓ(x · v)` at `0`;
  and `k · (x · v) = Ad(k)(x) · (k · v)`.

## Proof

*Point evaluations.* Among the subspaces
`{f ∈ S : ev f x = 0 for x ∈ t}`, `t` finite, a minimal one exists because
`S` is Artinian; by minimality it is contained in the kernel of every
evaluation, so it is zero by injectivity of `ev`. The restriction of
`finsetEvaluation ev t` to `S` is then injective and has a linear left
inverse `r`, and `L = ℓ ∘ r`.

*Tangent curves.* Write `f` near `g` as `F ∘ c` with `F` smooth on an open
set of coordinates (`IsSmoothReal`, coordinates `D.realCoordinates`). The
coordinates of `g γ(t)` are the image of `g · γ(t)` under a linear map, so
they have derivative `c(g X)` at `0`; the chain rule
(`HasFDerivAt.comp_hasDerivAt_of_eq`) and the Library formula
`rightDerivative_eq_of_localModel` for the right derivative in local
coordinates give the claim.

*Finiteness.* `automorphicToSmooth` is an injective map from `𝒜(GG)` to the
smooth functions intertwining the two `K_∞`-actions, and automorphic forms
are `K_∞`-finite as smooth functions (`mem_smoothAutomorphicForms_iff`); the
Library lemma `FiniteVectors.isFiniteVector_map_iff` transfers finiteness.

*Continuity.* The point value `(k · φ)(x, h) = φ(x k, h)` is continuous in
`k` because a smooth function on `GG(ℝ)` is continuous
(`KottwitzReal.continuous_of_isSmoothReal`). For a linear form `ℓ` on `W`
and `v ∈ W`, the orbit `k ↦ k · v` stays in the finite-dimensional span `S`
of the translates of `v`; on `S`, `ℓ` factors through evaluation at finitely
many points, so `k ↦ ℓ(k · v)` is a finite combination of continuous point
values.

*Derivatives.* A tangent curve of `D.archimedeanPair C` has the form required
by `hasDerivAt_mul_of_tangent`, with tangent vector `x = 1 ⊗ X`. On the
finite-dimensional span of the translates `γ(t) · v` and of `x · v`, `ℓ`
again factors through finitely many point evaluations, and at each point
`p = (y, h)` the derivative of `t ↦ v(y γ(t), h)` at `0` is
`(R_X v(·, h))(y) = (x · v)(p)`. The derivative of the composite with the
linear form on `ℂ^t` follows from the chain rule.

*Covariance* is the Library identity
`automorphicKAction_automorphicLie_apply`.
