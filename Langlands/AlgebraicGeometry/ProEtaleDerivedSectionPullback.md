# Derived pullback of global sections of degree-zero complexes

Let `Λ` be a commutative condensed coefficient ring and `p : S ⟶ T` a morphism of schemes. The
pullback `(p)^*⟦Λ⟧` of pro-étale module objects is exact, and its total left derived functor
`L((p)^*⟦Λ⟧)` (weil-conjectures) is a monoidal functor between the derived categories. For a
module object `N` on `S` and `φ : (p)^*⟦Λ⟧ 𝟙 ⟶ N`, the module
`Langlands.CategoryTheory.LeftDerivedSingleHom` defines the morphism
`leftDerivedSingleHom (p)^*⟦Λ⟧ φ : L((p)^*⟦Λ⟧)(𝟙[0]) ⟶ N[0]`: the counit of the derived functor,
followed by `φ` in degree zero. The tensor unit of the derived category is `𝟙[0]`.

## The unit comparison

`εIso_hom_comp_leftDerivedSingleHom`: the unit comparison `𝟙 ≅ L((p)^*⟦Λ⟧) 𝟙` of the monoidal
functor `L((p)^*⟦Λ⟧)`, followed by `leftDerivedSingleHom (p)^*⟦Λ⟧ φ`, is the morphism
`(ε ≫ φ)[0]` of degree-zero complexes, where `ε : 𝟙 ≅ (p)^*⟦Λ⟧ 𝟙` is the unit comparison of the
pullback of module objects.

Proof. By `leftDerivedSingleHom_comp`, `leftDerivedSingleHom (p)^*⟦Λ⟧ φ` is
`leftDerivedSingleHom (p)^*⟦Λ⟧ ε⁻¹` followed by `(ε ≫ φ)[0]`. The weil-conjectures lemma
`CondensedRing.leftDerivedUpperStarUnitIso_hom_eq` says that
`leftDerivedSingleHom (p)^*⟦Λ⟧ ε⁻¹` is the morphism `(leftDerivedUpperStarUnitIso Λ p).hom`, and
the unit comparison of `L((p)^*⟦Λ⟧)` is by definition its inverse, so the first two factors
cancel.

The lemma `leftDerivedUpperStarUnitIso_hom_eq` is stated for the monoidal structure
`CondensedRing.monoidal_upperStar` on the pullback of module objects, from which weil-conjectures
builds the monoidal structure of the derived pullback. The module therefore removes the
competing instance `ModuleRingedComparison.internalPullMonoidal` (equal to it, but not by
definition), so that `ε` above denotes the unit comparison of `CondensedRing.monoidal_upperStar`.

## Composites

`leftDerivedUpperStarCompOfEq_inv_app_single`: let `q : T ⟶ B`, `pq : S ⟶ B` with
`h : p ≫ q = pq`, let `M` be a module object on `B`, and let `u : 𝟙 ⟶ L((q)^*⟦Λ⟧)(M[0])` be a
global section with `u ≫ leftDerivedSingleHom (q)^*⟦Λ⟧ (𝟙 _) = w[0]` for a section
`w : 𝟙 ⟶ (q)^*⟦Λ⟧ M`. Then the pullback of `u` along `p`, namely the unit comparison
`𝟙 ≅ L((p)^*⟦Λ⟧) 𝟙`, then `L((p)^*⟦Λ⟧) u`, then the inverse of the composition isomorphism
`leftDerivedUpperStarCompOfEq Λ h : L((pq)^*⟦Λ⟧) ≅ L((q)^*⟦Λ⟧) ⋙ L((p)^*⟦Λ⟧)` (weil-conjectures),
followed by the identification `leftDerivedSingleHom (pq)^*⟦Λ⟧ (𝟙 _)` of `L((pq)^*⟦Λ⟧)(M[0])`
with `((pq)^*⟦Λ⟧ M)[0]`, is `s[0]` for the pulled-back section
`s = upperStarSectionMap Λ p h M w` of weil-conjectures, that is
`ε ≫ (p)^*⟦Λ⟧ w ≫ (upperStarComp Λ p q).inv` followed by the transport along `h`.

Proof. After substituting `h`, `leftDerivedUpperStarCompOfEq Λ rfl` is by definition
`Functor.leftDerivedFunctorFactorIso (upperStarComp Λ p q)`, and `upperStarSectionMap` reduces to
`ε ≫ (p)^*⟦Λ⟧ w ≫ (upperStarComp Λ p q).inv`. The lemma
`leftDerivedFunctorFactorIso_inv_app_single` of `LeftDerivedSingleHom` (applied to
`e = upperStarComp Λ p q`) rewrites the last three factors as
`leftDerivedSingleHom (p)^*⟦Λ⟧ ((p)^*⟦Λ⟧ w ≫ (upperStarComp Λ p q).inv)`, and
`εIso_hom_comp_leftDerivedSingleHom` finishes the proof.

Both statements are internal to the Library: they express, for complexes concentrated in degree
zero, that the derived pullback is computed by the exact pullback of module objects compatibly
with its unit and composition comparisons.
