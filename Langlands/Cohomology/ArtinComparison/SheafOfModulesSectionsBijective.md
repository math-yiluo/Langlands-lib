# Morphisms of sheaves of modules that are bijective on sections near every point

This module gives tools for proving that a morphism of sheaves of modules is an isomorphism.
The morphism only has to be checked on the sections over small opens.

## Isomorphisms on a site

`sheafOfModules_isIso_iff_bijective` states that a morphism `φ : M ⟶ N` of sheaves of modules
over a sheaf of rings on any site is an isomorphism exactly when the map of sections
`φ.val.app X` is bijective for every object `X`. The functor that forgets to presheaves of
abelian groups (`SheafOfModules.forget` followed by `PresheafOfModules.toPresheaf`) reflects
isomorphisms. A morphism of presheaves is an isomorphism when each component is one
(`NatTrans.isIso_iff_isIso_app`). In a concrete category, an isomorphism is a bijective
morphism (`ConcreteCategory.isIso_iff_bijective`).

`presheafOfModules_map_bijective` states that the restriction maps of a presheaf of modules
along isomorphisms of the site are bijective.

## Bijectivity over the opens inside a given open

On a topological space `T` with a sheaf of rings `R`, `SectionsBijectiveOn φ V` says that `φ`
is bijective on the sections over every open `W ≤ V`. This property behaves as follows:

- `SectionsBijectiveOn.comp`: it is stable under composition.
- `SectionsBijectiveOn.of_comp_right` and `SectionsBijectiveOn.of_comp_left`: if `φ ≫ ψ` and one
  factor have it, so does the other factor.
- `SectionsBijectiveOn.mono`: it passes to smaller opens.
- `SectionsBijectiveOn.of_eq`: it is transported along an equality of morphisms.
- `sectionsBijectiveOn_of_isIso`: every isomorphism has it over every open.
- `SectionsBijectiveOn.pushforward`: let `p : T ⟶ T'` be continuous. If `φ` has the property over
  the preimage of `V`, then its direct image along `p` has it over `V`. The sections of a direct
  image over `W` are the sections over the preimage of `W`, so the proof only uses that taking
  preimages is monotone.

`isIso_homOfLE_of_ge` and `sheafOfModules_map_homOfLE_bijective` treat restriction between two
opens that are equal, that is, each contained in the other.

## The local criterion

`isIso_of_forall_exists_sectionsBijectiveOn` is the statement that being an isomorphism of
sheaves is local. Suppose every point `x` of `T` has an open neighbourhood `V x` such that `φ`
is bijective on sections over the opens inside `V x`. Then `φ` is an isomorphism.

The proof fixes an open `W` and covers it by the opens `W ⊓ V x` for `x ∈ W`. It works with the
sheaves of abelian groups underlying `M` and `N`.

- Injectivity: if `φ s = φ t`, the restrictions of `s` and `t` to each `W ⊓ V x` have equal
  images under `φ`. They are therefore equal, so `s = t` because sections of a sheaf that agree
  locally are equal (`TopCat.Sheaf.eq_of_locally_eq'`).
- Surjectivity: given a section `b` of `N` over `W`, each restriction of `b` to `W ⊓ V x` has a
  preimage under `φ`. On the overlaps these preimages agree, because `φ` is injective there and
  commutes with restriction. They glue to a section `s` of `M` over `W`
  (`TopCat.Sheaf.existsUnique_gluing'`), and `φ s = b` because the two sides agree locally.
