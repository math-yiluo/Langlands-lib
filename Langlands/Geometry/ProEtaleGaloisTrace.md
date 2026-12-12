# The trace of a finite étale Galois covering on compactly supported cohomology

`Langlands/Geometry/ProEtaleGaloisTrace.lean`, namespace
`Langlands.Geometry.LambdaAdicRealization`.

Let `ℓ` be a prime and `k` a field whose characteristic is a prime different from `ℓ`. Let
`X, Y` be separated `k`-schemes of finite type (objects of `Over (Spec k)`), and `g : Y ⟶ X` a
morphism over `k` whose underlying morphism of schemes is finite, étale and surjective. Let `Γ` be
a finite group and `ρ : Γ → (Y ⟶ Y)` an action of `Γ` on `Y` over `X` (`hρ : ρ i ≫ g = g`) that
composes covariantly (`hmul : ρ a ≫ ρ b = ρ (a * b)`) and is Galois
(`hgal : AlgebraicGeometry.ProEtale.IsGaloisAction g ρ`: the graphs of the `ρ i` cover
`Y ×_X Y`). For a finite geometric torsor these hypotheses hold with `ρ a = deck a⁻¹`
(`Langlands.Geometry.ProEtaleTorsorGaloisAction`).

The weil-conjectures package constructs, for such data and any commutative condensed ring `Λ`,
the derived Galois trace
`AlgebraicGeometry.ProEtale.CondensedRing.derivedGaloisTrace Λ g hρ hmul hgal : Lg^* ⋙ Rg_* ⟶ 𝟭`
on the derived category of pro-étale `Λ`-module objects on `X`
(`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.GaloisCoverTrace`). It is the derived
trace of the trace `g^* ⋙ g_* ⟶ 𝟭` of the Galois covering on module objects (`galoisTrace`). The
package proves that the unit of `Lg^* ⊣ Rg_*` followed by the trace is `|Γ|`, and that the trace
followed by the unit is the sum over `a ∈ Γ` of the derived action `derivedGaloisAction a`. This module carries it to bounded constructible `ℚ̄_ℓ`-complexes and to compactly
supported cohomology. No purity isomorphism enters.

## Declarations

All declarations take `ℓ`, `g` with instances `[IsFinite g.left] [Etale g.left]
[Surjective g.left]`, and `hρ hmul hgal` as above, where `Γ` is a `Group` and a `Fintype`. Write
`g^*`, `Rg_*`, `Rg_!`, `Rg^!` for `boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g`,
`boundedConstructibleLowerStar ℓ g`, `boundedConstructibleLowerShriek ℓ g` and
`boundedConstructibleUpperShriek ℓ g`, and `RΓ_c(X, -)` for
`boundedConstructibleLowerShriek ℓ (toPoint X)`.

- `boundedConstructibleGaloisTrace ℓ g hρ hmul hgal : g^* ⋙ Rg_* ⟶ 𝟭`: the restriction of
  `derivedGaloisTrace` for `Λ = ℚ̄_ℓ`. At `M` it is `derivedGaloisTrace` at the underlying complex
  of `M` (`boundedConstructibleGaloisTrace_app_hom`, by definition).
- `boundedConstructibleGaloisLowerShriekTrace ℓ g hρ hmul hgal : g^* ⋙ Rg_! ⟶ 𝟭`: the isomorphism
  `Rg_! ≅ Rg_*` of the proper morphism `g` (`boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl`),
  followed by `boundedConstructibleGaloisTrace`.
- `proEtaleGaloisTrace ℓ g hρ hmul hgal M : RΓ_c(Y, g^* M) ⟶ RΓ_c(X, M)`: the inverse of the
  composition isomorphism `RΓ_c(X, Rg_! -) ≅ RΓ_c(Y, -)`
  (`boundedConstructibleLowerShriekCompToPoint ℓ g`), followed by `RΓ_c(X, -)` of
  `boundedConstructibleGaloisLowerShriekTrace` at `M`.
- `proEtaleGaloisTrace_eq`: `proEtaleGaloisTrace` written as the inverse of the composition
  isomorphism, then `RΓ_c(X, -)` of `Rg_! ≅ Rg_*`, then `RΓ_c(X, -)` of
  `boundedConstructibleGaloisTrace`.
- `torsorUpperStarToUpperShriek ℓ g hρ hmul hgal : g^* ⟶ Rg^!`: the mate of
  `boundedConstructibleGaloisLowerShriekTrace` under the adjunction `Rg_! ⊣ Rg^!`
  (`boundedConstructibleUpperShriekAdjunction ℓ g`). At `M` it is the adjunct of the trace
  `Rg_! g^* M ⟶ M`.
- `lowerShriek_map_torsorUpperStarToUpperShriek_comp_counit`: `Rg_!` of
  `torsorUpperStarToUpperShriek` at `M`, followed by the counit of `Rg_! ⊣ Rg^!` at `M`, is
  `boundedConstructibleGaloisLowerShriekTrace` at `M`.

## Proofs

`boundedConstructibleGaloisTrace` is natural because `derivedGaloisTrace` is: morphisms of bounded
constructible complexes are morphisms of the underlying complexes, and `g^*`, `Rg_*` act on them as
the derived functors do. `boundedConstructibleGaloisTrace_app_hom` holds by definition, and
`proEtaleGaloisTrace_eq` unfolds the definitions and splits the image of a composite.

`torsorUpperStarToUpperShriek` is natural by the naturality of the adjunction bijection in both
variables together with the naturality of `boundedConstructibleGaloisLowerShriekTrace`. Its counit
form is the inverse adjunction bijection (`Adjunction.homEquiv_counit`) applied to the adjunct.

## Sources

The trace of a finite étale morphism and its description `x ↦ ∑_{γ ∈ Γ} γ^* x` for a Galois
covering are in SGA 4, Exposé XVII, 6.2. For constructible `ℚ̄_ℓ`-complexes on the pro-étale
site, Bhatt–Scholze, *The pro-étale topology for schemes*, §6.8. The construction here takes the
trace from the package's `derivedGaloisTrace`, which builds it from the sum over `Γ`.
