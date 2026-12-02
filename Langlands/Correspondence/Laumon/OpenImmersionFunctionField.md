# Function fields and generic points along an open immersion

The module `Langlands.Correspondence.Laumon.OpenImmersionFunctionField`, namespace
`Langlands.Henniart.Laumon`, collects the identifications that an open immersion `j : Y → X` of
integral schemes induces at the generic points: of function fields, of their algebraic and
separable closures, of sections over an open `W ⊆ Y` and over its image `j(W)`, and of generic
geometric stalks of `ℓ`-adic sheaves. These are standard facts (an open immersion is a local
isomorphism, so it identifies the local rings at the generic points); the module proves them in
the form that the Swan conductor and the generic rank of the Library use.
`Langlands.Correspondence.Laumon.OpenImmersionSheafSwan` and
`Langlands.Correspondence.Laumon.AffineLineEulerPoincareReduction` import it.

## Declarations

| Declaration | Statement |
| --- | --- |
| `openImmersionFunctionFieldHom` (+ `IsIso` instance) | the isomorphism `K(X) → K(Y)` of function fields, a morphism in `CommRingCat` |
| `SpecMap_openImmersionFunctionFieldHom_fromSpecStalk` | `Spec K(Y) → Spec K(X) → X` is `Spec K(Y) → Y → X` (generic points) |
| `openImmersionAlgebraicClosureEquiv` | an isomorphism `K(X)^alg ≃ K(Y)^alg` extending it |
| `openImmersionGenericGeometricIso` | the induced isomorphism `Spec K(Y)^alg ≅ Spec K(X)^alg` |
| `openImmersionGenericGeometricIso_hom_comp` | it carries the generic geometric point of `X` to the generic geometric point of `Y` followed by `j` |
| `openImmersionFunctionFieldEquiv`, `openImmersionFunctionFieldEquiv_apply` | the same isomorphism as a ring isomorphism `K(X) ≃+* K(Y)` |
| `openImmersionSepClosureAlgebra`, `isSepClosure_openImmersionSepClosureAlgebra` | `K(Y)^sep` is a separable closure of `K(X)` through `K(X) ≃ K(Y)` |
| `openImmersionSepClosureEquiv` | an isomorphism `K(X)^sep ≃+* K(Y)^sep` of the `SeparableClosure`s |
| `openImmersionSepClosureEquiv_algebraMap` | it extends `openImmersionFunctionFieldEquiv` |
| `nonempty_image_of_isOpenImmersion` (instance) | the image `j(W)` of a nonempty open `W` is nonempty |
| `appIso_hom_germToFunctionField`, `algebraMap_appIso_hom` | the isomorphism `Γ(X, j(W)) ≅ Γ(Y, W)` (`Scheme.Hom.appIso`) is compatible with the maps to the function fields and `K(X) ≅ K(Y)` |
| `genericStalkOpenImmersionIso` | `(j^*G)_η̄ ≅ G_η̄` for an `ℓ`-adic sheaf `G` on `X` |
| `finrank_genericStalk_openImmersion` | the two generic stalks have the same dimension |

The isomorphisms of algebraic and of separable closures are chosen
(`IsAlgClosure.equivOfEquiv`, `IsSepClosure.equiv`): only their compatibility with
`K(X) ≅ K(Y)` is recorded and used.

## Proofs

The open immersion `j` maps the generic point of `Y` to that of `X`
(`genericPoint_eq_of_isOpenImmersion`). The function field map is the specialization map between
the stalks of `X` at the two equal points (an isomorphism, `isIso_stalkSpecializes_of_eq`)
followed by the stalk map of `j` at the generic point of `Y`, an isomorphism since `j` is an open
immersion. Its compatibility with the generic points is
`Scheme.SpecMap_stalkSpecializes_fromSpecStalk` followed by
`Scheme.SpecMap_stalkMap_fromSpecStalk`.

For algebraic closures, `IsAlgClosure.equivOfEquiv` extends `K(X) ≃ K(Y)`. Applying `Spec` and
the compatibility at the generic points gives `openImmersionGenericGeometricIso_hom_comp`. For
separable closures, `K(Y)^sep` with the composite `K(X) ≃ K(Y) → K(Y)^sep` is separably closed
and separable over `K(X)` (`Algebra.IsSeparable.of_equiv_equiv`), so `IsSepClosure.equiv` gives a
`K(X)`-algebra isomorphism `K(X)^sep ≃ K(Y)^sep`; its compatibility with the algebra maps is the
`commutes` field of the algebra isomorphism.

For an open `W` of `Y`, `Scheme.Hom.appIso_hom` writes `Γ(X, j(W)) ≅ Γ(Y, W)` as the map on
sections of `j` followed by a restriction; composing with the germs at the generic points
(`Scheme.germToFunctionField`) and using `TopCat.Presheaf.germ_res`,
`TopCat.Presheaf.germ_stalkSpecializes` and `Scheme.Hom.germ_stalkMap` gives
`appIso_hom_germToFunctionField`.

The stalk of `j^*G` at the generic geometric point of `Y` is the stalk of `G` at its composite
with `j` (`upperStarStalkIso`); by `openImmersionGenericGeometricIso_hom_comp` this composite is
the generic geometric point of `X` precomposed with an isomorphism, and the stalk at a geometric
point precomposed with an isomorphism is unchanged (`stalkFunctorIsoComp`). Applying
`WeilCoefficients.toModuleCat` gives `genericStalkOpenImmersionIso`, and its underlying linear
equivalence gives `finrank_genericStalk_openImmersion`.
