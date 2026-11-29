# Coherence of derived pullbacks of an input along commutative squares

Module `Langlands.Correspondence.Laumon.DerivedPullbackCoherence`. It proves identities
between the isomorphisms that compare composite derived pullbacks of complexes of
condensed modules: the composition isomorphisms `leftDerivedUpperStarComp Λ p r :
L(p ≫ r)^* ≅ L(r)^* ⋙ L(p)^*`, their variants `leftDerivedUpperStarCompOfEq Λ h` along an
equation `h : p ≫ r = pr`, and the square comparisons `pullbackSquareComparison Λ sq :
L(g)^* ⋙ L(p')^* ≅ L(p)^* ⋙ L(g')^*` of a commutative square `sq : CommSq g' p' p g`.
All three come from weil-conjectures (namespace `AlgebraicGeometry.ProEtale.CondensedRing`).
The module also contains transport lemmas for equations of composites in an arbitrary
category.

These are internal lemmas of the Library. They are formal consequences of the coherence
lemmas of weil-conjectures listed below, and they serve the comparison of nearby-cycles
actions under a change of chart in `Langlands.Correspondence.Laumon.StrictTraitBaseChangeGalois`.

## Transport lemmas

`comp_eq_comp_comp_of_heq` and `comp_comp_eq_comp_comp_of_heq` turn an equation
`x ≫ y = p ≫ q ≫ r` (respectively `x ≫ y ≫ w = p ≫ q ≫ r`) into the same equation for
morphisms `x'`, `y'`, … between objects `a'`, `b'`, …, given equalities `a = a'`, … of the
objects and heterogeneous equalities `HEq x x'`, … of the morphisms. `functor_map_heq_of_eq`,
`natTrans_app_heq_of_eq` and `functor_map_app_heq_of_eq` supply such heterogeneous
equalities: the images under a functor of equal morphisms, and the components of a natural
transformation (or their images under a functor) at equal objects. With these lemmas an
equation stated for one presentation of its objects is restated for another, equal
presentation; in the uses of this Library the object equalities are proved by `rfl`.

## Composition isomorphisms

- `leftDerivedUpperStarCompOfEq_hom_app_eqToHom`: for `h : p ≫ r = pr`, the component of
  `leftDerivedUpperStarCompOfEq Λ h` at `K` is `eqToHom` (along `h`) followed by the
  component of `leftDerivedUpperStarComp Λ p r`. The proof substitutes `h`.
- `pullbackSquareComparison_hom_app_comp_compOfEq_inv`: for a square
  `sq : CommSq g' p' p g` and its equation `h : g' ≫ p = p' ≫ g`, the square comparison at
  `K` followed by the inverse of `leftDerivedUpperStarCompOfEq Λ h` at `K` is the inverse of
  `leftDerivedUpperStarComp Λ p' g` at `K`. The proof writes the square comparison as
  `c(p', g)⁻¹ ≫ eqToHom ≫ c(g', p)` (weil-conjectures' `pullbackSquareComparison_hom_app`),
  writes `leftDerivedUpperStarCompOfEq Λ h` as `eqToHom ≫ c(g', p)` by the previous lemma, and
  cancels `c(g', p)` against its inverse.

## Pullbacks of an input along two squares

`compOfEq_inputComparison` concerns two commutative squares with the same right side
`q : X₁ ⟶ X`,

- `w : CommSq proj₁ c q proj₀`, i.e. `proj₁ ≫ q = c ≫ proj₀` with `c : T₁ ⟶ T₀`, and
- `w' : CommSq proj₁' c' q proj₀'`, i.e. `proj₁' ≫ q = c' ≫ proj₀'` with `c' : T₁' ⟶ T₀'`,

and maps `g₁ : T₁' ⟶ T₁`, `g₀ : T₀' ⟶ T₀` with `h : c' ≫ g₀ = g₁ ≫ c`,
`π₁ : g₁ ≫ proj₁ = proj₁'` and `π₀ : g₀ ≫ proj₀ = proj₀'`. For a complex `B` on `X` it states
that the two resulting identifications of `L(g₁ ≫ c)^* Lproj₀^* B` with
`Lproj₁'^* Lq^* B` agree:

- through `w`: the composition isomorphism `L(g₁ ≫ c)^* ≅ Lg₁^* Lc^*`, then `Lg₁^*` of the
  comparison of `w` at `B`, then the inverse of `leftDerivedUpperStarCompOfEq Λ π₁`;
- through `w'`: `leftDerivedUpperStarCompOfEq Λ h : L(g₁ ≫ c)^* ≅ Lc'^* Lg₀^*`, then `Lc'^*`
  of the inverse of `leftDerivedUpperStarCompOfEq Λ π₀` at `B`, then the comparison of `w'`
  at `B`.

The proof substitutes `π₁` and `π₀`, precomposes both sides with the isomorphism
`c(g₁ ≫ c, proj₀)` at `B`, and reduces each side to `eqToHom` followed by the composition
isomorphism `c(g₁ ≫ proj₁, q)` at `B`. The two reductions are the private chases
`chase_left` and `chase_right`. Their inputs are three instances of the associativity
`leftDerivedUpperStarComp_assoc_app` (for `g₁, c, proj₀`, for `g₁, proj₁, q` and for
`c', g₀, proj₀`), the image of a square comparison under a derived pullback
(`map_pullbackSquareComparison_hom_app`), the expression of the comparison of `w'` by
composition isomorphisms (`pullbackSquareComparison_hom_app`), the change of a factor of a
composition isomorphism along an equation (`leftDerivedUpperStarComp_hom_app_eqToHom`), and
`leftDerivedUpperStarCompOfEq_hom_app_eqToHom`.

## External declarations

At weil-conjectures commit `a25955cde4f85f67bef3149a6efc3efe20c22132`:

- `leftDerivedUpperStarComp` is in `SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`
  and `leftDerivedUpperStarComp_assoc_app` in
  `SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence`;
- `pullbackSquareComparison` is in `SixFunctors.ProEtale.ModuleObject.Derived.Localizing`;
- `leftDerivedUpperStarComp_hom_app_eqToHom`, `pullbackSquareComparison_hom_app` and
  `map_pullbackSquareComparison_hom_app` are in
  `SixFunctors.ProEtale.ModuleObject.Derived.SquareComparisonCoherence`;
- `leftDerivedUpperStarCompOfEq` is in `SixFunctors.NearbyCycles.HomComp`.

The theorems of this module depend only on `propext`, `Classical.choice` and `Quot.sound`.
