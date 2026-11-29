# Morphisms from the unit complex over a strictly henselian local ring

The module `Langlands.Cohomology.EtaleStrictlyHenselianHom` proves two statements about the small
étale site of the spectrum of a strictly henselian local ring `R`, with coefficients in a
commutative ring `Λ`.

The mathematical background is the standard fact that over a strictly henselian local ring the
global sections of an étale sheaf are its stalk at the closed point, so that taking global sections
is exact. Consequently `Hom(Λ[0], L) = Γ(Spec R, H⁰(L))` for `L` bounded below, and pulling back
to a geometric point over the closed point is bijective on these groups.

## Declarations

- `AlgebraicGeometry.Etale.isIso_globalSectionsUpperStarMap_comp_closedGeometricPoint R g G`: for a
  separably closed field `Ω`, a morphism `g : Spec Ω ⟶ Spec κ` to the spectrum of the residue
  field `κ` of `R` and a sheaf `G` of `Λ`-modules on `(Spec R)_ét`, the restriction of global
  sections `Γ(Spec R, G) ⟶ Γ(Spec Ω, (g ≫ s₀)^* G)` along `g ≫ s₀` is an isomorphism, where
  `s₀ = Scheme.closedGeometricPoint R : Spec κ ⟶ Spec R`.
- `AlgebraicGeometry.Etale.bijective_upperStar_map_singleFreeSheafTerminal R t ht L`: let
  `t : Spec Ω ⟶ Spec R` (`Ω` separably closed) be such that the restriction of global sections
  along `t` is an isomorphism for every sheaf (hypothesis `ht`). Then for every
  `L ∈ D⁺((Spec R)_ét, Λ)` the pullback `D⁺(t^*)` is bijective on morphisms
  `Λ[⊤][0] ⟶ L`, where `Λ[⊤]` is the free sheaf on the terminal object of the small étale site.

## Proofs

For the first statement, the composition law of the restriction maps
(`AlgebraicGeometry.Etale.globalSectionsUpperStarMap_comp`) writes the restriction along
`g ≫ s₀`, followed by the isomorphism induced by `(g ≫ s₀)^* ≅ g^* s₀^*`, as the restriction along
`s₀` followed by the restriction along `g`. The restriction along `s₀` is an isomorphism over a
strictly henselian local ring (`AlgebraicGeometry.Etale.isIso_globalSectionsUpperStarMap_closedGeometricPoint`),
and the restriction along `g` is one because `κ` is separably closed
(`AlgebraicGeometry.Etale.isIso_globalSectionsUpperStarMap_of_isSepClosed`). Hence the restriction
along `g ≫ s₀` is an isomorphism (`IsIso.of_isIso_fac_right`).

For the second statement, `AlgebraicGeometry.Etale.globalSectionsUpperStarMap_derivedHomToSections`
gives a commutative square: the map `β ↦ (Λ[⊤][0] ≅ t^*(Λ[⊤][0])) ≫ D⁺(t^*) β`, followed by the
identification of morphisms out of `Λ[⊤][0]` with sections of `H⁰` over `Spec Ω`, equals the
identification of morphisms out of `Λ[⊤][0]` with sections of `H⁰(L)` over `Spec R`, followed by
the restriction along `t`. Both identifications are bijective, `R` and the separably closed field
`Ω` being strictly henselian (`AlgebraicGeometry.Etale.bijective_derivedHomToSections_terminal`),
and the restriction is bijective by `ht`. Cancelling these bijections and the bijection given by
precomposition with an isomorphism leaves the bijectivity of `D⁺(t^*)` on `Hom(Λ[⊤][0], L)`. The
argument follows the proof of
`AlgebraicGeometry.Etale.isIso_globalSectionsUpperStarMap_homology_zero_of_isIso_unit` in
weil-conjectures, read in the opposite direction.
