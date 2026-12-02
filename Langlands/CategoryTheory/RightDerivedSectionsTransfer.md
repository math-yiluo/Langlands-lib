# Cohomology of a right derived functor with the abelian groups of another

The module `Langlands.CategoryTheory.RightDerivedSectionsTransfer` computes the cohomology groups
of a right derived functor `RG` by morphisms out of a fixed object of the derived category. It
applies when `G` has the same underlying functor to abelian groups as a functor `H` with an
exact left adjoint. It extends the module `Langlands.CategoryTheory.RightDerivedSectionsDetection`
from isomorphism detection to finiteness and trivial actions, and composes the computation with
a second adjunction of derived categories.

The typical use is with coefficient sections: `H` is the sections functor of sheaves of modules,
viewed as modules over a ring `R`, and `G` is the same functor viewed as modules over another
ring `R'`.

## Setting

`A` is an abelian category with K-injective resolutions, `R` and `R'` are rings, and

- `E ⊣ H` is an adjunction with `E : ModuleCat R ⥤ A` additive and exact;
- `G : A ⥤ ModuleCat R'` is additive, and
  `e : G ⋙ forget₂ _ AddCommGrpCat ≅ H ⋙ forget₂ _ AddCommGrpCat`.

For the composite results, `B` is a second abelian category, `Lf ⊣ Rf` is an adjunction
between `D(A)` and `D(B)` with `Lf` additive and `Rf` compatible with the shifts, `P` is a
projective object of `B`, and `i : P[0] ≅ Lf(E(R)[0])`.

## Declarations

- `rightDerivedHomologyForget₂Iso H G adj e n`: the natural isomorphism of functors
  `D(A) ⥤ AddCommGrp` between the underlying abelian group of `Hⁿ(RG W)` and
  `Hom(E(R)[0], W⟦n⟧)`.
- `finite_homology_rightDerivedFunctor_obj_iff`: `Hⁿ(RG W)` is finite if and only if
  `Hom(E(R)[0], W⟦n⟧)` is.
- `homology_rightDerivedFunctor_map_eq_id`: if post-composition with `φ⟦n⟧` fixes every
  morphism `E(R)[0] ⟶ W⟦n⟧`, then `φ : W ⟶ W` acts as the identity on `Hⁿ(RG W)`.
- `rightDerivedHomologyForget₂CompIso H G adj e adj' P i n`: the natural isomorphism of functors
  `D(B) ⥤ AddCommGrp` between the underlying abelian group of `Hⁿ(RG(Rf W))` and
  `Hom(P, Hⁿ W)`.
- `finite_homology_rightDerivedFunctor_obj_comp_iff`: `Hⁿ(RG(Rf W))` is finite if and only if
  `Hom(P, Hⁿ W)` is.
- `homology_rightDerivedFunctor_map_comp_eq_id`: an endomorphism `φ` of `W` acting as the
  identity on `Hⁿ W` acts as the identity on `Hⁿ(RG(Rf W))`.
- `finite_hom_biproduct`: in a preadditive category, morphisms from `X` to a finite biproduct
  `⨁ Y` form a finite set when the morphisms from `X` to each `Y i` do.
- `finite_hom_of_epi`: morphisms from a projective object `P` to a quotient `Z` of `Y` form a
  finite set when those to `Y` do.

All declarations are in the namespace `Langlands.CategoryTheory`.

## Proofs

`rightDerivedHomologyForget₂Iso` is a composite of natural isomorphisms:

1. `forget₂ (Hⁿ(RG W)) ≅ Hⁿ(D(forget₂)(RG W))`
   (`Functor.mapDerivedCategoryHomologyFunctorIso` of weil-conjectures, the forgetful functor
   being exact);
2. `D(forget₂) ∘ RG ≅ R(G ⋙ forget₂)` (`Functor.rightDerivedFunctorCompMapDerivedCategoryIso`);
3. `R(G ⋙ forget₂) ≅ R(H ⋙ forget₂)`, induced by `e` (`Functor.rightDerivedFunctorNatIso`);
4. the same two steps backwards for `H`;
5. `forget₂ (Hⁿ(RH W)) ≅ Hom(E(R)[0], W⟦n⟧)`, the inverse of
   `shiftFunctorCompPreadditiveCoyonedaSingleLeftAdjointIso` of the module
   `Langlands.CategoryTheory.RightDerivedSectionsDetection`.

The finiteness criterion transports finiteness along the underlying equivalence of the
component at `W`. For the trivial action, naturality of the isomorphism at `φ` shows that the
image of `Hⁿ(RG φ)` under `forget₂` is the identity, since post-composition with `φ⟦n⟧` is the
identity by hypothesis; `forget₂` is faithful.

`rightDerivedHomologyForget₂CompIso` composes the first isomorphism, taken at `Rf W`, with

- the shift compatibility `(Rf W)⟦n⟧ ≅ Rf (W⟦n⟧)` of `Rf`;
- the adjunction `Hom(E(R)[0], Rf (W⟦n⟧)) ≅ Hom(Lf(E(R)[0]), W⟦n⟧)`
  (`Adjunction.preadditiveCoyonedaObjIso` of weil-conjectures);
- `i`, giving `Hom(P[0], W⟦n⟧)`;
- `Hom(P[0], W⟦n⟧) ≅ Hom(P, Hⁿ W)` for projective `P`
  (`DerivedCategory.shiftFunctorCompPreadditiveCoyonedaObjSingleFunctorZeroIso` of
  weil-conjectures).

Its two consequences are proved like those of the first isomorphism. A map acting as the
identity on `Hⁿ W` acts as the identity on `Hom(P, Hⁿ W)`.

`finite_hom_biproduct` embeds `X ⟶ ⨁ Y` into the finite product of the sets `X ⟶ Y i` by the
projections. `finite_hom_of_epi` maps `P ⟶ Y` onto `P ⟶ Z` by composition with the epimorphism,
surjectively because `P` is projective.
