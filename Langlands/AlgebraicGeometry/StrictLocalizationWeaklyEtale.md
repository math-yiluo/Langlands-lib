# The strict localization of an arbitrary scheme is weakly étale

For a scheme `S` and a geometric point `s : Spec Ω ⟶ S` with `Ω` a separably closed field, the
module `Langlands.AlgebraicGeometry.StrictLocalizationWeaklyEtale` proves that the structure
morphism `Scheme.strictLocalizationToBase s : S_(s) ⟶ S` of the strict localization is weakly
étale, without any hypothesis on `S`. Mathematically, the strict henselization of a local ring of
`S` is a filtered colimit of étale algebras over an affine open neighbourhood, hence ind-étale, and
ind-étale maps are weakly étale (Bhatt–Scholze, *The pro-étale topology for schemes*,
arXiv:1309.1198v2, Proposition 2.3.3(1)); the resulting statement for strict localizations is
*loc. cit.*, Example 4.1.5.

The weil-conjectures package proves the affine case,
`AlgebraicGeometry.Scheme.weaklyEtale_strictLocalizationToBase` (requiring `[IsAffine S]`). This
module removes the affineness hypothesis.

## Declarations

- `AlgebraicGeometry.Scheme.exists_isOpenImmersion_comp_eq`: a morphism `s : Spec Ω ⟶ S` from the
  spectrum of a field factors as `s' ≫ j` through an open immersion `j : Spec R ⟶ S` from an
  affine scheme.
- `AlgebraicGeometry.Scheme.weaklyEtale_strictLocalizationToBase'` (instance): for every scheme
  `S` and every `s : Spec Ω ⟶ S` with `Ω` separably closed, `strictLocalizationToBase s` is weakly
  étale.

## Proof

For the factorization, Mathlib's `Scheme.exists_Spec_apply_eq` gives an affine open immersion
`j : Spec R ⟶ S` whose image contains the image under `s` of the unique point of `Spec Ω`. The
image of `s` is therefore contained in the image of `j`, and `IsOpenImmersion.lift` gives the
factorization `s' ≫ j = s`.

For the instance, write `s = s' ≫ j` as above. The comparison map of strict localizations
`strictLocalizationMap j s'` is an isomorphism because `j` is an open immersion
(`AlgebraicGeometry.Scheme.isIso_strictLocalizationMap_of_isOpenImmersion`), and composing it with
the structure morphism of `S_(s)` gives `strictLocalizationToBase s' ≫ j`
(`AlgebraicGeometry.Scheme.strictLocalizationMap_comp_strictLocalizationToBase`). Hence
`strictLocalizationToBase (s' ≫ j)` is the composite of the inverse of an isomorphism, the
structure morphism of the strict localization of the affine scheme `Spec R` (weakly étale by the
affine case) and the open immersion `j`. Isomorphisms and open immersions are weakly étale and
weakly étale morphisms are stable under composition, so instance search concludes.
