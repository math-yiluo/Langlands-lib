# Local Fourier stalks under an extension of the constants

Module `Langlands.Correspondence.Laumon.LocalFourierStalkConstantExtension`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.LocalFourierKernelConstantExtension` (the comparison of local
Fourier kernels `nonempty_localFourierKernel_extension`) and
`Langlands.Correspondence.Laumon.EndConstantExtensionNearby` (the comparison of nearby cycles
`nearbyExtensionMap` and its compatibility with the actions). From the Library it also imports
`LocalTameFourierReduction` (the statement being proved and `endConstantExtensionRes`),
`LocalFourierNearby` (the nearby stalk and its comparison with the local Fourier stalk),
`LocalFourierInfinityZeroStalkComparison` (`leftDerivedUpperStarLisseComplexIso`) and
`VanishingCyclesTriangleProof` (`vanishingCyclesTriangle`). From the `weil-conjectures` package
it imports the tactic module `WeilConjectures.Tactic.TransportExact`.

Let `k → k₁` be an extension of finite fields, `ℓ` a prime different from the characteristics,
`ψ` a character of `k` and `φ` a phase. Let `g = localFourierProductExtension k k₁` be the map
`T₁ ×_{k₁} T₁' → T ×_k T'` of products of end traits. For an isomorphism
`e : Lg^* K_ψ(C) ≅ K_ψ₁(C₁)` of local Fourier kernels, the module constructs an isomorphism of
degree-one local Fourier stalks `localFourierStalk ℓ ψ φ C ≅ localFourierStalk ℓ ψ₁ φ C₁`. The
isomorphism carries the action of `endConstantExtensionRes k k₁ σ₁`, for any local Fourier system
over `k`, to the action of `σ₁`, for any local Fourier system over `k₁`. With the kernel
comparison for `ψ₁ = ψ ∘ Tr_{k₁/k}`, this proves the stalk assertion of Laumon (1987), (2.5.2),
p. 165, `exists_localFourierStalk_constantExtension`.

The stalk is compared through the nearby stalk. The Library's `localFourierNearbyComparisonIso`
identifies the local Fourier stalk with the degree-one stalk of the nearby cycles at the lifted
closed pair. This identification is equivariant for every local Fourier system
(`localFourierNearbyComparisonIso_equivariant`), so only nearby stalks have to be compared.

## Category-level lemmas

- `isoOfBijectiveHom n hn` and `isoOfBijectiveHom_hom`: a morphism of modules with bijective
  underlying map, as an isomorphism whose underlying morphism is `n`.
- `comp_eq_comp_of_hom_apply`: two composites of morphisms of modules agree when they agree on
  every element.
- `comp_eq_comp_of_heq`: an intertwining relation `a' ≫ n' = n' ≫ b'` transfers along equalities
  of objects to heterogeneously equal morphisms `a`, `n`, `b`.
- `conj_trans_hom_comm`: conjugating an intertwining isomorphism by two intertwining
  isomorphisms gives an intertwining isomorphism.

## Nearby stalks at rational points

Let `f : X → Spec (endRing k)` and `f₁ : X₁ → Spec (endRing k₁)` be charts with a map `g` over the
map of end traits, `e : Lg^* B ⟶ B₁` a morphism of complexes, and `x₀`, `x₀₁` rational points over
the closed points with `x₀₁ ≫ g = b ≫ x₀`. Here `b : Spec k₁ → Spec k` is the scheme morphism
`Spec.map` of the algebra map `k → k₁`.

- `rationalNearbyStalkExtension`: the map of degree-`n` stalks of nearby cycles at the lifts
  `rationalStrictChartPoint x₀ hx₀` and `rationalStrictChartPoint x₀₁ hx₀₁`. It is the
  cohomology of `pointStalkPullback` of `nearbyExtensionMap Λ g hg e`, along the map of strict
  special fibres and the map of strict residue rings (`rationalStrictChartPoint_extension`).
- `bijective_rationalNearbyStalkExtension`: for finite fields, if the map of strict charts and
  `e` are isomorphisms, this map is bijective, by `isIso_nearbyExtensionMap` and
  `bijective_homology_pointStalkPullback`.
- `rationalNearbyStalkExtension_action`: if `endClosureMap k k₁` intertwines `σ` and `σ₁`, the map
  intertwines `rationalPointStalkAction` of `σ` for the action `nearbyCyclesAction` with that of
  `σ₁`. The identity is checked on elements with `nearbyExtension_pointStalkAction`. Its point
  hypotheses are `rationalStrictChartPoint_galois` and `strictResidueGalois_extension`.
- `rationalTriangleStalkExtension`, `triangleNearbyStalk_eq`,
  `homology_rationalPointStalkAction_heq`, `triangleNearbyStalkAction_heq`,
  `rationalTriangleStalkExtension_heq` and `rationalTriangleStalkExtension_action`: the same
  map and identity on the second vertices of the specialization triangles, which are the nearby
  cycles, with the canonical actions `nearbyCyclesTriangleAction`. The two families of actions
  agree value by value. `homology_rationalPointStalkAction_heq` takes this pointwise
  agreement as hypothesis, and `comp_eq_comp_of_heq` transfers the identity.

## Degree-one local Fourier stalks

- `isIso_localFourierStrictChartExtensionMap`: the map of strict charts of the products of end
  traits is an isomorphism, by `isIso_strictChartExtensionMap` and the Cartesian square
  `isPullback_localFourierProductExtension`.
- `localFourierNearbyStalkExtension`, `bijective_localFourierNearbyStalkExtension` and
  `localFourierNearbyStalkExtension_action`: the map of degree-one nearby stalks at the closed
  pairs `localFourierClosedPoint` induced by a morphism `e` of kernels. It is bijective when `e`
  is an isomorphism, and it intertwines the nearby action of `endConstantExtensionRes k k₁ σ₁`
  over `k` with that of `σ₁` over `k₁`. The intertwining hypothesis on `endClosureMap` is
  `endClosureMap_endConstantExtensionRes`.
- `localFourierStalkExtensionIso`: the inverse of `localFourierNearbyComparisonIso` over `k`,
  then the nearby stalk map as an isomorphism, then `localFourierNearbyComparisonIso` over `k₁`.
- `localFourierStalkExtensionIso_equivariant`: for any `S : LocalFourierSystem k` and
  `S₁ : LocalFourierSystem k₁`, this isomorphism intertwines `localFourierStalkAction ℓ ψ φ S C`
  at `endConstantExtensionRes k k₁ σ₁` with `localFourierStalkAction ℓ ψ₁ φ S₁ C₁` at `σ₁`. This
  is `conj_trans_hom_comm` with `localFourierNearbyComparisonIso_equivariant` on both sides.
- `exists_localFourierStalk_constantExtension`: for `S : LocalFourierSystem k` and a lisse sheaf
  `V` on the punctured source trait over `k`, there is `S₁ : LocalFourierSystem k₁` such that
  the degree-one stalk over `k` of `localFourierInput ℓ V`, with the action restricted along
  `endConstantExtensionRes k k₁`, is equivariantly isomorphic to the degree-one stalk over `k₁`
  of `localFourierInput ℓ (endLisseConstantExtension k k₁ ℓ V)` for the character
  `traceCharacter k ψ k₁`. The system `S₁` is the one given by
  `vanishingCyclesTriangle` for the chart of the product over `k₁`. The kernel isomorphism is
  `nonempty_localFourierKernel_extension`, with the input comparison
  `leftDerivedUpperStarLisseComplexIso`.
