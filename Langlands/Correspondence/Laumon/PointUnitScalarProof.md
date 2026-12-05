# Endomorphisms of the unit at a point act on all stalk cohomology by their scalar

The module `Langlands.Correspondence.Laumon.PointUnitScalarProof` proves
`PointUnitScalarStatement` of `Langlands.Correspondence.Laumon.PointUnitScalarStatement`
(theorem `Langlands.Henniart.Laumon.pointUnitScalarAction`).

Source: the statement is internal to the Library. It is a general fact about the monoidal
derived category of module objects on a point, with no single literature source. The Library
uses it in `UnramifiedStrictLineReductionStatement` (module
`Langlands.Correspondence.Laumon.UnramifiedStrictLineReductionStatement`). There it carries the
degree-zero action on an unramified line, supplied by `UnramifiedLineResidueScalarStatement`, to
all stalk cohomology. That reduction belongs to the compatibility of the local Fourier transforms
with unramified twists, which Henniart (1988), §4.3, printed p. 510, asserts. Henniart cites
Laumon (1987), (2.5.2), printed p. 165, which gives the compatibility with extension of the base
field. The proof follows the outline in the Remarks of `PointUnitScalarStatement.md`.

## Statement

For a commutative condensed ring `Λ`, a commutative ring `F` and an endomorphism `s : 𝟙 ⟶ 𝟙` of
the unit of the derived category `D(Spec F)` of `Λ`-module objects on the pro-étale site of
`Spec F`: if `s` induces the multiplication by `c ∈ Γ Λ` on the degree-zero cohomology of the
point stalk complex of `𝟙` (`pointComplexMap Λ s`), then for every complex `C` and every
`n : ℤ`, the endomorphism `e = (ρ_ C).inv ≫ C ◁ s ≫ (ρ_ C).hom` of `C` induces the
multiplication by `c` on the `n`-th cohomology of the point stalk complex of `C`.

## Notation

`π = toSpecZ (Spec F) : Spec F ⟶ Spec ℤ`, `Lπ^*` its derived pullback and `Λ[-n]`
(`specZUnitShift Λ n`) the shifted unit on `Spec ℤ`. `pointUnitScalar n c` is the endomorphism
of `Lπ^*(Λ[-n])` induced by the multiplication by `c` (module
`Langlands.Correspondence.Laumon.PointUnitEnd`). `pointSectionsHomEquiv Λ n C` (module
`Langlands.Correspondence.Laumon.PointStalkHom`) is the additive equivalence between the `n`-th
cohomology of the point stalk complex of `C` and the morphisms `Lπ^*(Λ[-n]) ⟶ C`.

## Declarations

All are in the namespace `Langlands.Henniart.Laumon`.

- `pointSectionsHomEquiv_pointComplexMap Λ n h y`: for `h : P ⟶ P'`, `pointSectionsHomEquiv`
  carries the map induced in degree `n` by `pointComplexMap Λ h` to composition with `h`. It
  combines `pointSectionsHomEquiv_map` with the naturality of the adjunction `Lπ^* ⊣ Rπ_*`
  (`Adjunction.homEquiv_naturality_right`).
- `pointUnitIso Λ : Lπ^*(Λ[-0]) ≅ 𝟙`. It is `pointUnitShiftIso Λ 0`, then the identification of
  the shift by `-0` with the identity (`shiftFunctorZero'`), then `Λ_P[0] ≅ 𝟙`
  (weil-conjectures' `DerivedCategory.singleFunctorObjUnitIso`, for the regular module
  `Λ_P`, which is the unit of the category of module objects).
- `pointUnitShiftComparison Λ n : Lπ^*(Λ[-n]) ≅ Lπ^*(Λ[-0])⟦-n⟧`, from
  `Λ[-n] = Λ[-0]⟦-n⟧` (`shiftFunctorAdd'`) and the commutation of `Lπ^*` with shifts.
- `pointUnitShiftComparison_hom_comp Λ n c`: `pointUnitShiftComparison` carries
  `pointUnitScalar n c` to `(pointUnitScalar 0 c)⟦-n⟧'`.
- `comp_rightUnitor_whiskerLeft_pointUnit Λ s c hs n C v`: assume
  `hs : (pointUnitIso Λ).hom ≫ s = pointUnitScalar 0 c ≫ (pointUnitIso Λ).hom`. Then every
  `v : Lπ^*(Λ[-n]) ⟶ C` satisfies `v ≫ e = pointUnitScalar n c ≫ v`.
- `pointUnitIso_hom_comp_eq Λ s c hs`: the degree-zero hypothesis of the statement implies the
  hypothesis `hs` of the previous lemma.
- `pointUnitScalarAction`: the theorem `PointUnitScalarStatement.{u}`.

## Proof

1. Degree zero (`pointUnitIso_hom_comp_eq`). Let `y` be the cohomology class corresponding to
   `(pointUnitIso Λ).hom` under `pointSectionsHomEquiv Λ 0 𝟙`. Its image under the map induced
   by `s` corresponds to `(pointUnitIso Λ).hom ≫ s` (`pointSectionsHomEquiv_pointComplexMap`).
   By hypothesis this image is `c • y`, which corresponds to
   `pointUnitScalar 0 c ≫ (pointUnitIso Λ).hom` (`pointSectionsHomEquiv_smul`).
2. All degrees (`comp_rightUnitor_whiskerLeft_pointUnit`). This applies
   `Langlands.CategoryTheory.comp_rightUnitor_whiskerLeft_conj_of_shift` (module
   `Langlands.CategoryTheory.UnitEndRightAction`) with `m = -n`, `B = Lπ^*(Λ[-0])`,
   `φ = pointUnitIso Λ`, `σ = pointUnitScalar 0 c`, `X = Lπ^*(Λ[-n])`,
   `κ = pointUnitShiftComparison Λ n` and `τ = pointUnitScalar n c`. The shift data come from
   weil-conjectures: the commutation of `- ⊗ 𝟙` with shifts is
   `DerivedCategory.commShiftTensorRight`, and its naturality in the second variable is
   `Functor.CommShift₂.commShift_flip_map` for the instance
   `DerivedCategory.commShift₂CurriedTensor`. The compatibility of the right unitor of `𝟙` with
   shifts is `DerivedCategory.rightUnitor_commShift`.
3. Conclusion (`pointUnitScalarAction`). Apply the injective map `pointSectionsHomEquiv Λ n C`.
   The left side becomes `pointSectionsHomEquiv Λ n C y ≫ e`
   (`pointSectionsHomEquiv_pointComplexMap`). The right side becomes
   `pointUnitScalar n c ≫ pointSectionsHomEquiv Λ n C y` (`pointSectionsHomEquiv_smul`). Step 2
   applied to `v = pointSectionsHomEquiv Λ n C y` identifies them.

## Remarks

- No linear structure on the derived category is used. The degree-zero hypothesis is
  transported to all objects by the naturality of the right unitor, and to all degrees by the
  compatibility of the derived tensor product with shifts.
- The category and monoidal instances that instance search finds on the derived category of
  module objects (`ModuleRingedComparison.compactInternalDerivedCategory` and
  `compactInternalDerivedMonoidal` of weil-conjectures) are definitionally equal to those
  carried by the weil-conjectures lemmas above, but not syntactically equal. The proof
  therefore passes the shift instances explicitly.
- The module imports `WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.TensorColimits`
  and `WeilConjectures.CategoryTheory.ModuleObjects.DerivedCategory`, which provide the closed
  monoidal structure on module objects required by `DerivedCategory.rightUnitor_commShift`.
- The proof uses only the standard axioms.
