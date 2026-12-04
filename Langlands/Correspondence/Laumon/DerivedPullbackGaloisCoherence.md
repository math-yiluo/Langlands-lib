# Coherence of derived pullbacks along squares of strict charts with Galois automorphisms

Module `Langlands.Correspondence.Laumon.DerivedPullbackGaloisCoherence`. It collects the
coherence facts used by `chartMapExchange_hom₃_galois` (module
`Langlands.Correspondence.Laumon.ChartConeMapEquivariance`): identities between composition
isomorphisms of derived pullbacks, the commutation of the maps of charts with the Galois
automorphisms, and two lemmas of pure category theory.

## Composition isomorphisms

- `leftDerivedUpperStarCompOfEq_hom_app_comp_inv_app`: two transported composition isomorphisms
  `leftDerivedUpperStarCompOfEq` of the same factorization `p ≫ r` differ by `eqToHom`.
- `compOfEq_input_galois`: for `s : Y₁ ⟶ Y₂` over `v : Z₁ ⟶ Z₂` (`s ≫ p₂ = p₁ ≫ v`) and
  endomorphisms `g₁`, `g₂` over the identities (`gᵢ ≫ pᵢ = pᵢ`) with `g₁ ≫ s = l = s ≫ g₂`, the two
  identifications `L(l)^* Lp₂^* B ⟶ Lp₁^* Lv^* B`, through `Lg₁^*` and through `Ls^*`, agree. The
  proof reduces both to the inverse composition isomorphism of `l ≫ p₂` followed by an `eqToHom`
  and `leftDerivedUpperStarComp Λ p₁ v`, using the associativity lemmas
  `leftDerivedUpperStarCompOfEq_hom_app_assoc` and `leftDerivedUpperStarCompOfEq_inv_app_assoc`
  (module `Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence`).

## Galois squares

For a map `u : X₁ ⟶ X₂` over `Spec A` (`hu : u ≫ f₂ = f₁`) and `σ` fixing `ι`:

- `strictChartGalois_comp_strictChartMap`, `strictChartGenericGalois_comp_strictChartGenericMap`,
  `traitNearbyGenericGalois_comp_traitNearbyGenericMap`: the maps of strict charts, of generic
  fibres over `K^nr` and of geometric generic fibres induced by `u` commute with the Galois
  automorphisms of `σ` (each by `pullback.hom_ext`). The corresponding square of special fibres is
  `strictChartSpecialGaloisSquare` (module
  `Langlands.Correspondence.Laumon.VanishingCyclesNaturalProperExchange`).

## Category theory

- `triangle_map_comp_hom₃`: for a functor `T` to triangles, the third components of `T.map a` and
  `T.map b` compose to the third component of `T.map (a ≫ b)`.
- `action_chase`: a diagram chase in an arbitrary category. From two factorizations `hB`, `hA` of a
  common morphism `El`, two naturality squares, an identification `htail` of the tails, a relation
  `hq` between the isomorphisms `cs`, `esA` and the morphism `q`, and a factorization `hfm`, it
  derives `F₁Eu ≫ F₁cu ≫ E₁ ≫ c₁ = q ≫ fm ≫ Eu ≫ cu`. It is stated abstractly so that the
  equivariance theorem only instantiates it.

## Source

These are coherence facts of the Library's derived pullbacks on pro-étale module objects (internal
to the Library). They serve the compatibility of the exchange of specialization cones with the
Galois automorphisms of the strict trait, which Laumon 1987, Lemme (2.4.2.1), printed p. 162,
uses for the comparison of vanishing cycles as Galois modules.
