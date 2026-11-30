# Inertia invariants of the rational Tate module are the Tate module of the special identity component

The module `Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof` proves
`Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateStatement` as the theorem
`Langlands.AbelianScheme.strictHenselianInertiaInvariantTate`. It also constructs an
explicit equivalence, `NeronModel.inertiaInvariantTateEquiv`.

## Setting

`W` is a strictly Henselian discrete valuation ring with fraction field `L` and residue
field `k`, and `k̄` is the algebraic closure of `k`. `A` is an abelian scheme over `Spec L`
with Néron model `N`. `ℓ` is a prime invertible in `W`. `s : Spec Ω ⟶ Spec L` is a
geometric point with `Ω` algebraically closed. `i : J ⟶ N.geometricSpecialFibre` is a
homomorphism satisfying `GroupScheme.IsRelativeIdentityComponent`. The fixed subspace
`⨅ g, ker (ρ g - 1)` of the statement is `Tate.PrimeAdic.rationalFixed s
(geometricFiberFinite s) torsionFiniteEtale A ℓ hu`, by definition.

## Contents

- `NeronModel.geometricPointsHom N s : N(W) →* A(s)` is `NeronModel.genericPointsHom`
  followed by `Tate.pointRestriction s`. `geometricPointsHom_injective`: it is injective,
  because `genericPointsHom` is bijective and `s` is an epimorphism (`epi_spec_field`).
- `NeronModel.levelMonodromy_fixed_iff_exists`: an `ℓ^n`-torsion point of `A` at `s` is
  fixed by the fundamental group exactly when it lies in the image of `geometricPointsHom`.
  This is `Tate.levelMonodromy_fixed_iff` (`Spec L` is connected and Noetherian, `s` is an
  epimorphism), combined with the surjectivity of `genericPointsHom`.
- `NeronModel.fixedTateEquiv`: `rationalFixed ≃ₗ[ℚ_[ℓ]] Rational N.group (Spec W)`. It is
  `Tate.PrimeAdic.rationalFixedEquiv` applied to `geometricPointsHom`.
  `fixedTateEquiv_apply` computes it on `rationalPointMap ℓ (geometricPointsHom s) w`.
- `NeronModel.specialTateEquiv` (`W` strictly Henselian):
  `Rational N.group (Spec W) ≃ₗ[ℚ_[ℓ]] Rational N_k̄ (Spec k̄)`. It is the rational Tate map
  of `specialPointsHom`. That map is bijective on every `ℓ^n`-torsion level
  (`specialPointsHom_level_bijective`), so `rationalPointMapEquivOfLevel` applies.
- `NeronModel.identityComponentTateEquiv`:
  `Rational J (Spec k̄) ≃ₗ[ℚ_[ℓ]] Rational N_k̄ (Spec k̄)`. It is the rational Tate map of
  postcomposition with `i`. That map is injective, because `i` is an open immersion
  (`postcompPoints_injective_of_isOpenImmersion`). `N_k̄` is smooth and quasi-compact over
  `k̄`, as base changes of `N.property.smooth` and `N.property.quasiCompact`. So by
  `exists_pos_pow_lift_of_isOpenImmersion` a fixed positive power of every `k̄`-point of
  `N_k̄` comes from `J`, and `rationalPointMapEquiv` applies.
- `NeronModel.inertiaInvariantTateEquiv` is `fixedTateEquiv`, then `specialTateEquiv`, then
  the inverse of `identityComponentTateEquiv`.
- `rationalPointMap_inertiaInvariantTateEquiv`: for `w` in the rational Tate module of
  `N(W)` whose image under `geometricPointsHom` is fixed, apply `inertiaInvariantTateEquiv`
  to that image and then the rational Tate map of `i`. The result is
  `rationalPointMap ℓ N.specialPointsHom w`. `rationalPointMap_inertiaInvariantTateEquiv_tmul`
  is the same identity on `a ⊗ pointMap ℓ (geometricPointsHom s) x`, with value
  `a ⊗ pointMap ℓ N.specialPointsHom x`.
- `strictHenselianInertiaInvariantTate` gives `inertiaInvariantTateEquiv` as the witness
  for `StrictHenselianInertiaInvariantTateStatement`.

## Route of the proof

The proof works on points and does not use the "finite part" of the quasi-finite torsion of
the Néron model, which SGA 7 IX (2.2.3) uses. In terms of torsion groups:

1. `A(Ω)[ℓ^n]^{π₁} = A(L)[ℓ^n] = N(W)[ℓ^n]`, by Galois descent of points
   (`levelMonodromy_fixed_iff`) and the Néron mapping property
   (`genericPointsHom_bijective`). On rational Tate modules this identifies the fixed
   subspace with `V_ℓ` of `N(W)` (`rationalFixedEquiv`).
2. `N(W)[ℓ^n] ≅ N_k̄(k̄)[ℓ^n]`. The `ℓ^n`-torsion of the smooth `N` is étale over `W`
   (`torsion_etale_of_smooth`). Over a strictly Henselian ring, sections of an étale
   scheme correspond to its geometric points over the special point
   (`eq_of_geometricSpecialPoint_comp_eq`, `exists_section_of_geometricSpecialPoint`).
3. `J(k̄) ⊆ N_k̄(k̄)` has image containing the `e`-th power of every point for some `e > 0`,
   because the component group of the quasi-compact `N_k̄` is finite. This becomes an
   isomorphism after `⊗ ℚ_ℓ`.

## Source

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`: Lemme 2.2.1, (2.2.3.1)–(2.2.3.3),
2.2.4 and Proposition 2.2.5. The statement's Markdown records how the Lean statement
translates these: rational instead of integral Tate modules, and the finite étale
fundamental group of `Spec L` instead of the inertia group. The equivalence constructed
here is rational. It is not claimed to come from an isomorphism of integral Tate modules.
