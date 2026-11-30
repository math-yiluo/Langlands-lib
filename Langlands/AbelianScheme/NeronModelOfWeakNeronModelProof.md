# Proof of `NeronModelOfWeakNeronModelStatement`

Module `Langlands.AbelianScheme.NeronModelOfWeakNeronModelProof`. The theorem
`Langlands.AbelianScheme.neronModelOfWeakNeronModel` proves the Library statement
`Langlands.AbelianScheme.NeronModelOfWeakNeronModelStatement`:

Let `R` be a discrete valuation ring with fraction field `K`, `B` an abelian variety over
`K`, and `W` a smooth, separated, quasi-compact `R`-scheme, locally of finite type, whose
generic fibre is isomorphic to `B` over `K` and which has the weak Néron mapping property
(`Langlands.AbelianScheme.WeakNeronMappingProperty`). Then there are an `R`-scheme `X`, an
isomorphism `B ≅ X_K` over `K` and an `R`-birational group law
`m : Langlands.AlgebraicGeometry.BirationalGroupLaw X.hom` such that

1. `X ⟶ Spec R` is smooth, separated, locally of finite type, quasi-compact and
   surjective;
2. every point of `X ×_R X` over the generic point of `Spec R` lies in the domain of `m`
   and in the images of both universal translations of `m`;
3. for every solution `σ` of `m` with `σ.domain = ⊤`, the structure morphism of the group
   scheme `σ.group` satisfies `NeronModelInfra.NeronModelPropertyBundle R K` (it is a
   Néron model of `B`).

## Proof

The theorem applies two results:

- `Langlands.AbelianScheme.translationExtensionModel` (module
  `Langlands.AbelianScheme.TranslationExtensionModelProof`) proves
  `Langlands.AbelianScheme.TranslationExtensionModelStatement`: from `W` it produces an
  `R`-scheme `X` with property 1 and an isomorphism `e : B ≅ X_K` with the translation
  extension property `Langlands.AbelianScheme.TranslationExtensionProperty R K B X e`.
  For every smooth `R`-scheme `Z` and every `K`-morphism `a : Z_K ⟶ B`, the morphism
  `(z, x) ↦ e (a(z) · e⁻¹(x))` of generic fibres extends to an `R`-morphism `t : V ⟶ X`
  on an open subscheme `V` of `Z ×_R X` which contains the generic fibre and meets every
  irreducible component of the closed fibre, with `(z, x) ↦ (z, t(z, x))` flat.
- `Langlands.AbelianScheme.TranslationExtension.neronModelOfWeakNeronModel_of_translationExtensionModel`
  (module `Langlands.AbelianScheme.TranslationExtension.NeronSolution`) proves the
  implication `TranslationExtensionModelStatement → NeronModelOfWeakNeronModelStatement`.
  It keeps `X` and `e` and takes `m` from
  `Langlands.AbelianScheme.TranslationExtension.exists_birationalGroupLaw_neron`, which
  gives properties 2 and 3 for a smooth separated `X` with the translation extension
  property.

The modules under `Langlands/AbelianScheme/TranslationExtension/` carry out the second
result:

- `Basic` and `Fibres`: points of `X` over `Spec K`, uniqueness of extensions from the
  generic fibre (for flat sources and separated targets), and the points of a scheme over
  `Spec R` that every open subset containing the generic fibre and meeting every
  irreducible component of the closed fibre must contain.
- `PartialInverse`: two morphisms on open subschemes that are inverse to each other where
  both composites are defined restrict to open immersions.
- `SelfTranslation`: the translation extension property with `Z = X` and `a` an
  endomorphism of `B` gives an extension `t : V ⟶ X` of `(x, y) ↦ a(x) · y` on an open `V`
  of `X ×_R X`, with `Φ = (pr₁, t)` flat. For two such extensions whose operations are
  inverse to each other in the second variable, one composite of the maps `Φ` is the
  inclusion where it is defined (by uniqueness of extensions), and every good point is in
  the image of the first `Φ`.
- `GroupLaw`: the birational group law `m` (`exists_birationalGroupLaw`), built from the
  extensions for `(x, y) ↦ x · y` and `(x, y) ↦ x⁻¹ · y`. On the open `leftDomain` where
  the second extension undoes the first, the map `(x, y) ↦ (x, x y)` is an open immersion
  (`PartialInverse`). The domain of `m` is `leftDomain ∩ swap⁻¹(leftDomain)`, and on
  points over `Spec K` the law `m` is the group law of `B` transported by `e`.
  Commutativity of `B` makes `m` symmetric, so the universal right translation is the left
  one conjugated by the swap of factors. Associativity holds on the generic fibre and
  extends by uniqueness of extensions. Property 2 holds because every point over the
  generic point of `Spec R` is good, and every good point lies in the domain of `m` and in
  the images of both universal translations.
- `NeronSolution`: for a solution `σ` with `σ.domain = ⊤`, `X` is an open subscheme of
  the group `G = σ.group` with `X_K ≅ G_K`. Let `T` be a smooth `R`-scheme and
  `v : T_K ⟶ G_K` a `K`-morphism, and let `a : T_K ⟶ B` correspond to `v`. The
  translation extension property with `Z = T` extends `(z, x) ↦ a(z) · x` to a morphism
  `t'` on an open `V` of `T ×_R X`. The image of `V` in `T ×_R G` contains the generic
  fibre and meets every irreducible component of the closed fibre. Weil's extension
  theorem, in the form of
  `GoodReductionJacobian.RelativeGroupLaw.exists_opens_diagonal_difference_extension` and
  `GoodReductionJacobian.RelativeGroupLaw.exists_extension_of_diagonal_difference_extension`,
  then extends `t'` followed by `X ⟶ G` to a morphism `T ×_R G ⟶ G`. Its composite with
  `(id, ε)`, where `ε` is the unit section of `G`, extends `v`. Uniqueness of extensions
  is `NeronModelInfra.genericFibreRestrict_injective_of_flat_of_isSeparated`.

The Markdown page of each module describes its Lean proof in detail.

## Provenance

The statement is the passage from weak Néron models to Néron models in Bosch,
Lütkebohmert and Raynaud, *Néron Models* (Springer, 1990), literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page `p + 7`):
§4.3, Propositions 4 and 5 (printed pp. 106–108), with §4.4, Theorem 1 (Weil's extension
theorem, printed p. 109) and Corollary 4 (printed pp. 110–111), as used in §1.3 (printed
pp. 16–18).

The route differs from BLR in the choice of `X`. BLR glue the `ω`-minimal components of a
weak Néron model along their generic fibres (4.3/4) and show that translations by points
over the local rings of generic points of the closed fibre of a smooth base extend to open
immersions (4.3/4 (iii)). Here `X` is an open subscheme of the given model `W`, obtained in
`Langlands.AbelianScheme.TranslationExtensionModelProof`, and the relative statement
`TranslationExtensionProperty` over a smooth base `Z` takes the place of 4.3/4 (iii). The
birational group law is then constructed as in the proof of 4.3/5, and the Néron mapping
property of solutions follows the proof of 4.4/4.
