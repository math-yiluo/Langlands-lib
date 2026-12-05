# Restriction of the counit to a closed section

Module `Langlands.Correspondence.Laumon.ClosedSupportStalk`, namespace
`Langlands.Henniart.Laumon`. It imports weil-conjectures' modules
`SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleClosedPushforward`,
`SixFunctors.ProEtale.ModuleObject.Derived.LowerStarComp` and
`SixFunctors.ProEtale.ModuleObject.UpperLowerStar.BaseChange`. The coefficients are an arbitrary
commutative condensed ring `Λ` (`Sheaf (coherentTopology Profinite) Ab` with `MonObj` and
`IsCommMonObj`). Complexes are objects of the derived category of `Λ`-module objects on the
pro-étale site.

## Statements

- `isEquivalence_leftDerivedUpperStar_of_isIso`. For an isomorphism of schemes `f`, the derived
  pullback `Lf^*` is an equivalence of categories.
- `isIso_closedSupport_counit`. Let `f : X ⟶ Y` be a morphism of schemes, `j : U ⟶ X` a
  quasi-compact open immersion and `i : Z ⟶ X` a closed immersion with complementary images,
  such that `i ≫ f` is an isomorphism (so `i` is a section of `f` up to that isomorphism). Let
  `C` be a complex on `X` with `Lj^* C = 0`. Then the restriction to `Z` of the counit
  `Lf^* Rf_* C ⟶ C` of the adjunction `Lf^* ⊣ Rf_*`, that is
  `Li^* Lf^* Rf_* C ⟶ Li^* C`, is an isomorphism.

The second statement is the formal part of the stalk computation in Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil* (Publ. Math. IHÉS 65,
1987), (2.3.2): a complex on the special fibre `D × s̄` that vanishes on the open `A × s̄`
is supported on the section `∞ × s̄`. Its direct image to `s̄` therefore has the stalk at
`(∞, s̄)` as its stalk.

## Proofs

`isEquivalence_leftDerivedUpperStar_of_isIso`. weil-conjectures'
`leftDerivedUpperStarIsoMapDerivedCategory` identifies `Lf^*` with the functor induced on derived
categories by the exact pullback along `f`. That functor is an equivalence when `f` is an
isomorphism.

`isIso_closedSupport_counit`. Write `A = Li^* C`. Since `i ≫ f` is an isomorphism, `L(i ≫ f)^*`
is an equivalence, hence so is its right adjoint `R(i ≫ f)_*`. The compositor
`rightDerivedLowerStarComp` makes `Ri_* ⋙ Rf_*` an equivalence too. So the counit of the
composite adjunction `Li^* Lf^* ⊣ Rf_* Ri_*` is invertible. Its component at `A` is
`Li^*(ε_f) ≫ ε_i` (`Adjunction.comp_counit_app`). The counit `ε_i` at `A` is invertible
because `i` is a closed immersion, so `Li^*(ε_f)` at `Ri_* A` is invertible. Since `Lj^* C = 0`,
the unit `C ⟶ Ri_* Li^* C` is invertible
(`isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isZero`, in weil-conjectures'
`BoundedConstructibleClosedPushforward`). Naturality of `ε_f` along this unit, restricted by
`Li^*`, gives a commutative square whose other three sides are invertible. The restricted
counit at `C` is therefore invertible.
