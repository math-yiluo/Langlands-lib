# Equivariance of the strict Fourier target comparison

On the strict Fourier chart at \(\infty'\) over a finite field, the chart projection factors
through the strict identity chart of the target. For a prime ℓ invertible in the field and
an additive character in \(\overline{\mathbf Q}_{\ell}\), the comparison
`infiniteFourierTargetComparison` on the strict identity chart goes from the strict pullback of
the restriction of the compactified transform to the trait at \(\infty'\), to the direct image
along the chart map of the strict pullback of the chart kernel. This
is the comparison used for the nearby-cycles product of Laumon (1987), Proposition (2.3.3.1),
p. 161.

`IsInfiniteFourierTargetComparisonEquivariant` states that this comparison intertwines the
descent isomorphism of the pullback of the compactified transform, for the arithmetic Galois
automorphism of the strict identity chart, with the action `strictChartDirectImageGalois` on
the strict direct image of the chart kernel. The theorem
`infiniteFourierTargetComparison_equivariant` proves it for every Galois element.

The proof uses three lemmas about arbitrary categories.

- `comp_descent_of_factored_baseChange`: a composite of a restriction through a base change,
  the counit of an adjunction and composition isomorphisms commutes with two descent maps,
  when the base change through the factored vertical map is the counit composite and
  commutes with the descent maps, and the composition isomorphisms respect descent.
- `exists_map_comp_of_eq_map_comp_map`: a morphism \(F x ; F y ; z\) is \(F m ; z\) for
  \(m = x ; y\), with the intermediate objects written as the composite functors in which they
  occur.
- `descent_chase`: the cancellation of isomorphisms given up to `eqToHom`, which shows that
  the pullback composition isomorphism respects descent
  (`leftDerivedUpperStarComp_hom_app_respects_descent`) when the automorphism fixes the
  first map of the factorization.

The trait restriction `infiniteFourierTraitRestrictionMap` is the pullback of a morphism to
the direct image of the shifted kernel, followed by base change. The factorization of the
vertical map through the strict identity chart identifies base change with the counit
composite (`baseChangeMap_factored_vertical`). The Galois automorphisms preserve the maps from
the strict charts to the global source and target, so pasting the Galois square with the
base-change square gives `baseChangeMap_app_paste_of_eq` of `SelfModelBaseChange`. The first
abstract lemma then gives the equivariance.
