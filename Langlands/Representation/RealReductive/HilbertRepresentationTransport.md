# Transport of representations along intertwining isomorphisms

Module `Langlands.Representation.RealReductive.HilbertRepresentationTransport`.

This module moves the data of a unitary globalization along isomorphisms. It has three
parts: Fréchet and Hilbert representations along intertwining continuous linear maps,
`(𝔤, K)`-modules along linear equivalences, and both together. Its main result,
`exists_linearIsometryEquiv_of_isUnitaryGlobalization'`, derives from
`UnitaryGlobalizationStatement` that unitary globalizations are unique up to unitary
equivalence when the two Hilbert spaces lie in arbitrary universes.

`UnitaryGlobalizationStatement.{u, v, w}` quantifies over a module `V : Type w` and Hilbert
representations whose spaces are also in `Type w`. In an application one representation often
lives in one universe and the other in another, for example a discrete series representation
and a tempered representation. The corollary lifts everything to `ULift` in the universe
`max w w₁ w₂` and transports back.

All results are proved here. The uniqueness corollary assumes `UnitaryGlobalizationStatement`
as a hypothesis and applies its uniqueness clause after lifting the spaces to a common
universe. The Library proves that statement as `unitaryGlobalization`, which callers such as
the module `DiscreteSeriesTemperedPairing` supply.

## Intertwiners of Fréchet representations

Let `π₁`, `π₂` be Fréchet representations of `G` (`FrechetRepresentation`) and
`L : π₁.Space →L[ℂ] π₂.Space` a continuous linear map with `L (π₁(g) x) = π₂(g) (L x)` for
all `g` and `x`.

- `FrechetRepresentation.hasLieDerivativeFrechet_map`: if `dπ₁(X) x = y` in the sense of
  `HasLieDerivativeFrechet`, then `dπ₂(X) (L x) = L y`. `L` carries the difference quotients
  `t⁻¹ (π₁(exp tX) x − x)` to the difference quotients of `L x`, and it is continuous. The real
  scalar `t⁻¹` acts as the complex scalar `(t⁻¹ : ℂ)`, which `L` commutes with.
- `FrechetRepresentation.iteratedLieDerivativeFrechet_map`: on a smooth vector `x`, the
  iterated derivatives commute with `L`, by induction on the word.
- `FrechetRepresentation.map_mem_smoothVectorsFrechet`: `L` maps smooth vectors to smooth
  vectors. The derivatives of `L x` are the images of those of `x`, and the orbit maps of
  `L x` are the orbit maps of `x` followed by `L`.
- `FrechetRepresentation.lieDerivativeFrechet_map`: on a smooth vector, the derivative
  commutes with `L`.
- `FrechetRepresentation.map_mem_kFiniteVectors`: for any subgroup `K`, `L` maps `K`-finite
  vectors to `K`-finite vectors. The span of the `K`-orbit of `L x` is the image under `L` of
  the span of the `K`-orbit of `x`.
- `FrechetRepresentation.map_mem_harishChandraSpace`: `L` maps the Harish-Chandra space
  `harishChandraSpace R π₁` (smooth `K`-finite vectors, `K = R.maximalCompact`) into
  `harishChandraSpace R π₂`.
- `FrechetRepresentation.symm_intertwines`: the inverse of an intertwining continuous linear
  equivalence intertwines.
- `FrechetRepresentation.harishChandraSpaceEquivOfIntertwining`: an intertwining continuous
  linear equivalence `L` restricts to a linear equivalence of the Harish-Chandra spaces, given
  by `x ↦ L x` (`coe_harishChandraSpaceEquivOfIntertwining`).

## Hilbert representations

- `HilbertRepresentation.IsUnitary.of_linearIsometryEquiv`: unitarity passes along an
  intertwining linear isometric equivalence.
- `HilbertRepresentation.transport H L`: for a linear isometric equivalence
  `L : H.Space ≃ₗᵢ[ℂ] E` onto a complex Hilbert space `E`, the representation
  `g ↦ L ∘ H(g) ∘ L⁻¹` on `E` (`transport_action_apply`). It is jointly continuous because `L`
  and `L⁻¹` are continuous. `transportEquiv H L` is `L`, regarded as a map onto the space of the
  transport. It intertwines `H` with its transport (`transportEquiv_intertwines`), and its
  inverse intertwines back (`transportEquiv_symm_intertwines`). `IsUnitary.transport`: the
  transport of a unitary representation is unitary.

## `(𝔤, K)`-modules along linear equivalences

Let `e : V ≃ₗ[ℂ] W` be a linear equivalence of complex vector spaces, `ρ` a representation of a
group `K` on `V`, and `π : L →ₗ⁅ℂ⁆ Module.End ℂ V` a Lie algebra action.

- `conjRepresentation e ρ`: `k ↦ e ∘ ρ(k) ∘ e⁻¹`. `conjLieHom e π`: `X ↦ e ∘ π(X) ∘ e⁻¹`,
  through Mathlib's `LinearEquiv.lieConj`. `conjInvariantPositiveForm e b`: the form
  `(x, y) ↦ b(e⁻¹ x, e⁻¹ y)`. It is the pullback `InvariantPositiveForm.comap` of `b` along the
  injective intertwiner `e⁻¹`.
- `isGKModule_conj`: for pair data `P : Langlands.Archimedean.HarishChandraPair K L`,
  `P.IsGKModule ρ π` implies `P.IsGKModule (conjRepresentation e ρ) (conjLieHom e π)`. For the
  four clauses:
  - The orbit span of `w` is the image under `e` of the orbit span of `e⁻¹ w`.
  - A linear form `ℓ` on `W` gives the linear form `ℓ ∘ e` on `V`, which handles both the
    continuity clause and the derivative clause.
  - The compatibility with `Ad` follows by cancelling `e⁻¹ e`.
- `isAdmissibleGKModule_conj`: admissibility (`IsAdmissibleGKModule`, finite dimension of every
  `gkIntertwiners ρ d τ`) passes along `e`. The map `T ↦ e⁻¹ ∘ T` sends the intertwiners into
  `conjRepresentation e ρ` to intertwiners into `ρ`. Hence the former space lies in the image
  of the latter under `T ↦ e ∘ T`.
- `isFinitelyGeneratedGKModule_conj`: finite generation (`IsFinitelyGeneratedGKModule`)
  passes along `e`, with generating set `e '' s`. A stable subspace containing `e '' s`
  pulls back to a stable subspace containing `s`.

## Unitary globalizations

Here `R : RealReductiveGroup 𝔸 G`, `K = R.maximalCompact`, `(ρ, π)` is a `(𝔤_ℂ, K)`-module on
`V : Type w` and `b` a `K`-invariant positive definite form on `V`.

- `IsUnitaryGlobalization.of_linearIsometryEquiv`: a unitary globalization `(H₁, e)` gives the
  unitary globalization `(H₂, e')` for every intertwining linear isometric equivalence
  `L : H₁.Space ≃ₗᵢ[ℂ] H₂.Space` with `H₂` in the same universe. Here `e'` is `e` followed by
  `harishChandraSpaceEquivOfIntertwining`. The derivative clause uses
  `lieDerivativeFrechet_map` on the smooth vector `e x`.
- `IsUnitaryGlobalization'`: the four conditions of `IsUnitaryGlobalization`, for a Hilbert
  representation `H : HilbertRepresentation.{v, w₁} G` in an arbitrary universe `w₁`:
  - `H` is unitary;
  - `e` carries `ρ(k)` to `H(k)`;
  - `e` carries `π(1 ⊗ Y)` to `lieDerivativeFrechet R H.toFrechet Y`;
  - `e` carries `b` to the inner product of `H`.

  For `w₁ = w` it is `IsUnitaryGlobalization` (`isUnitaryGlobalization'_iff`, by `Iff.rfl`).
- `IsUnitaryGlobalization'.conj`: these conditions pass along a linear equivalence
  `eV : V ≃ₗ[ℂ] W` of the module together with an intertwining linear isometric equivalence of
  the Hilbert spaces. `(ρ, π, b)` is replaced by its transport along `eV`, and `e` by
  `eV⁻¹`, then `e`, then `harishChandraSpaceEquivOfIntertwining`.
- `exists_linearIsometryEquiv_of_isUnitaryGlobalization'` (**uniqueness of unitary
  globalizations across universes**). Assume:
  - `UnitaryGlobalizationStatement.{u, v, max w w₁ w₂}`;
  - `(ρ, π)` is a `(𝔤_ℂ, K)`-module (`R.IsGKModule ρ π`) that is admissible and finitely
    generated;
  - `b(π(1 ⊗ Y) x, y) + b(x, π(1 ⊗ Y) y) = 0` for `Y ∈ 𝔤`;
  - `(H₁, e₁)` and `(H₂, e₂)` satisfy `IsUnitaryGlobalization'`, with
    `H₁ : HilbertRepresentation.{v, w₁} G` and `H₂ : HilbertRepresentation.{v, w₂} G`.

  Then there is a linear isometric equivalence `U : H₁.Space ≃ₗᵢ[ℂ] H₂.Space` with
  `U H₁(g) = H₂(g) U` for all `g ∈ G` and `U (e₁ x) = e₂ x` for all `x ∈ V`.

  Proof:
  1. Let `V' = ULift V`. Transport `H₁` and `H₂` to `ULift H₁.Space` and `ULift H₂.Space`
     along Mathlib's `LinearIsometryEquiv.ulift`. The inner product on `ULift E` is that of
     `E`, through a private instance definition. All three spaces then lie in
     `Type (max w w₁ w₂)`.
  2. Transport `(ρ, π, b)` to `V'` along `ULift.moduleEquiv`. The module conditions hold on
     `V'` by `isGKModule_conj`, `isAdmissibleGKModule_conj` and
     `isFinitelyGeneratedGKModule_conj`, and skewness by cancelling `eV⁻¹ eV`. By
     `IsUnitaryGlobalization'.conj`, the two transports are unitary globalizations of the
     transported module.
  3. The uniqueness clause of `UnitaryGlobalizationStatement` gives a unitary `G`-isomorphism
     `U'` between the lifted spaces. `U` is the composite of the lift, `U'` and the inverse
     lift.

## Sources

The transport arguments are formal and follow no particular source. The uniqueness statement
that the corollary extends is the uniqueness part of `UnitaryGlobalizationStatement`. Its
sources are N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, Theorem 3.4.11,
printed pp. 85–86, and Harish-Chandra, *Representations of a semisimple Lie group on a Banach
space I*, Trans. Amer. Math. Soc. 75 (1953), Theorem 8, pp. 231–232.
