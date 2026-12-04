import Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLift
import Langlands.Correspondence.Laumon.LocalFourierLeftCompositionReduction
import Langlands.Correspondence.Laumon.LocalFourierLisseLiftProperties
import Langlands.Correspondence.Laumon.FourierEndZeroExtension
import Langlands.Correspondence.Laumon.FourierZeroExtensionReductionProof
import Langlands.Correspondence.Laumon.FourierZeroExtensionRankAtMostOne
import Langlands.Correspondence.Laumon.ZeroExtensionPerverseProof
import Langlands.Correspondence.Laumon.ZeroExtensionPullbackProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalShift

/-!
# The transform of `j_!F` at `∞'` from the finite-origin phase

For a lisse sheaf `F` on `𝔾_m` tame at `∞`, Laumon (1987), (2.5.6), printed p. 169, identifies
the restriction of the Fourier transform of `j_!F` to the punctured trait at `∞'` with
`F^(0,∞')(F|η₀)`. This module derives that identification, in the form
`LocalFourierZeroInfinityGlobalStatement`, from the finite-origin phase statement
`LocalFourierOriginPhaseLiftStatement` applied to the perverse complexes `K = j_!F[1]`
(`LocalFourierZeroInfinityGlobalReductionStatement`, proved by
`localFourierZeroInfinityGlobalReduction`).

The ingredients are a natural identification of `K|_{T₀}[-1]` with `j₀!(F|η₀)` by base change
for the extension by zero (`gmZeroExtensionOriginIso`), the hypotheses of the finite-origin
phase for `j_!F[1]` (perversity, lissity on `𝔾_m`, tameness at `∞` and a distinguished triangle
with zero first term), and the natural identification
`𝓗⁻¹(𝓕ψ(j_!F[1]))|η'_∞' ≅ 𝓗⁰(𝓕ψ(j_!F))|η'_∞'` (`gmFourierShiftedDualInfinityIso`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section BaseChange

/- Base change for the extension by zero along an open immersion. The module
`FourierEndZeroExtension` proves the same statements as private declarations; they are repeated
here. The generic base change below is stated with the coefficient monoid instance of the
six-functor library, so that its adjunctions and pullback comparisons are used without instance
transport. -/
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X X' Z Z' : Scheme.{u}} {j : X ⟶ Z} {g : Z' ⟶ Z} {j' : X' ⟶ Z'} {g' : X' ⟶ X}
  [IsOpenImmersion j] [IsOpenImmersion j']

/-- For any isomorphism `θ : Lj^* ⋙ Lg'^* ≅ Lg^* ⋙ Lj'^*`, the restriction to `X'` of the
exchange morphism `Lg'^* ⋙ j'_! ⟶ j_! ⋙ Lg^*` built from `θ` and the adjunctions `j_! ⊣ Lj^*`,
`j'_! ⊣ Lj'^*` is an isomorphism: both extensions by zero are fully faithful. -/
private theorem isIso_leftDerivedUpperStar_map_exchangeLeft_app
    (θ : L((j)^*⟦Λ⟧) ⋙ L((g')^*⟦Λ⟧) ≅ L((g)^*⟦Λ⟧) ⋙ L((j')^*⟦Λ⟧))
    (M : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsIso (L((j')^*⟦Λ⟧).map ((Adjunction.exchangeLeft
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j)
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j') θ).app M)) :=
  Adjunction.isIso_map_exchangeLeft_app _ _ θ M

omit [IsOpenImmersion j'] in
/-- In a cartesian square of schemes whose vertical maps `j`, `j'` are open immersions, the
range of `j'` is the preimage of the range of `j`. -/
private theorem range_eq_preimage_range_of_isPullback (sq : IsPullback g' j' j g) :
    Set.range j'.base = g.base ⁻¹' Set.range j.base := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨g' y, by rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]⟩
  · intro hx
    have hx' : x ∈ Set.range (pullback.snd j g).base := by
      rw [IsOpenImmersion.range_pullbackSnd]
      exact hx
    obtain ⟨z, rfl⟩ := hx'
    exact ⟨sq.isoPullback.inv z, by rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_snd]⟩

omit [IsOpenImmersion j] in
/-- The ranges of `j'` and of its reduced closed complement are complementary. -/
private theorem isCompl_range_closedComplement :
    IsCompl (Set.range j'.closedComplement.base) (Set.range j'.base) := by
  rw [Scheme.Hom.range_closedComplement]
  exact isCompl_compl.symm

/-- In a cartesian square, the closed complement of `X'` maps into the complement of `X`. -/
private theorem disjoint_range_closedComplement_comp (sq : IsPullback g' j' j g) :
    Disjoint (Set.range j.base) (Set.range (j'.closedComplement ≫ g).base) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hy' : j'.closedComplement y ∈ Set.range j'.base := by
    rw [range_eq_preimage_range_of_isPullback sq]
    exact ⟨x, by simpa only [Scheme.Hom.comp_apply] using hy.symm⟩
  exact (isCompl_range_closedComplement (j' := j')).disjoint.ne_of_mem (Set.mem_range_self y)
    hy' rfl

/-- Over the closed complement of `X'`, source and target of the exchange morphism of a
cartesian square vanish, so its restriction there is an isomorphism. -/
private theorem isIso_closedComplement_map_exchangeLeft_app
    (sq : IsPullback g' j' j g)
    (M : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsIso (L((j'.closedComplement)^*⟦Λ⟧).map ((Adjunction.exchangeLeft
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j)
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j')
      (pullbackSquareComparison Λ sq.toCommSq).symm).app M)) :=
  (isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint Λ j'
      j'.closedComplement (isCompl_range_closedComplement (j' := j')).symm.disjoint
      (L((g')^*⟦Λ⟧).obj M)).isIso
    ((isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint Λ j
        (j'.closedComplement ≫ g) (disjoint_range_closedComplement_comp sq) M).of_iso
      ((leftDerivedUpperStarComp Λ j'.closedComplement g).app (D((j)_!open⟦Λ⟧).obj M)).symm) _

/-- Ambient base change for extension by zero: for a cartesian square of schemes whose
vertical maps `j`, `j'` are open immersions, with `j'` quasi-compact, the exchange morphism
`Lg'^* ⋙ j'_! ⟶ j_! ⋙ Lg^*` of the pullback comparison of the square is an isomorphism at
every object. -/
private theorem isIso_exchangeLeft_app [QuasiCompact j'] (sq : IsPullback g' j' j g)
    (M : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    IsIso ((Adjunction.exchangeLeft
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j)
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j')
      (pullbackSquareComparison Λ sq.toCommSq).symm).app M) :=
  (jointlyReflectIsomorphisms_leftDerivedUpperStar_of_isCompl Λ j'.closedComplement j'
    isCompl_range_closedComplement).isIso_of_pairFunctor _
      (isIso_leftDerivedUpperStar_map_exchangeLeft_app Λ
        (pullbackSquareComparison Λ sq.toCommSq).symm M)
      (isIso_closedComplement_map_exchangeLeft_app Λ sq M)

/-- The base change isomorphism `j_! ⋙ Lg^* ≅ Lg'^* ⋙ j'_!` of a cartesian square whose
vertical maps are open immersions, inverse to the exchange morphism. -/
private def openLowerShriekBaseChangeIso [QuasiCompact j'] (sq : IsPullback g' j' j g) :
    D((j)_!open⟦Λ⟧) ⋙ L((g)^*⟦Λ⟧) ≅ L((g')^*⟦Λ⟧) ⋙ D((j')_!open⟦Λ⟧) :=
  haveI := fun M ↦ isIso_exchangeLeft_app Λ sq M
  haveI : IsIso (Adjunction.exchangeLeft
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j)
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j')
      (pullbackSquareComparison Λ sq.toCommSq).symm) :=
    NatIso.isIso_of_isIso_app _
  (asIso (Adjunction.exchangeLeft
    (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j)
    (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j')
    (pullbackSquareComparison Λ sq.toCommSq).symm)).symm

end BaseChange

section OpenOver

/-! Instance resolution does not identify `(fourierLine k).left` with `affineLine k`, so the
instances of the open subscheme `openOver X U` are recorded for a general `X` and applied to
`𝔾_m ⊆ A` below. -/

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) (U : X.left.Opens)

private theorem openOver_locallyOfFiniteType [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (openOver X U).hom :=
  inferInstance

private theorem openOver_quasiCompact [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    QuasiCompact (openOver X U).hom :=
  inferInstance

private theorem openOver_isSeparated [IsSeparated X.hom] : IsSeparated (openOver X U).hom :=
  inferInstance

private theorem openOver_compactSpace [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    CompactSpace (openOver X U).left :=
  inferInstance

private theorem openOver_quasiSeparatedSpace [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    QuasiSeparatedSpace (openOver X U).left :=
  inferInstance

private theorem openOverHom_isOpenImmersion : IsOpenImmersion (openOverHom X U).left :=
  inferInstance

end OpenOver

section ZeroExtension

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
local instance : LocallyOfFiniteType (openOver (fourierLine k) (gmOpen k)).hom :=
  openOver_locallyOfFiniteType (fourierLine k) (gmOpen k)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
local instance : QuasiCompact (openOver (fourierLine k) (gmOpen k)).hom :=
  openOver_quasiCompact (fourierLine k) (gmOpen k)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
local instance : IsSeparated (openOver (fourierLine k) (gmOpen k)).hom :=
  openOver_isSeparated (fourierLine k) (gmOpen k)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
local instance : CompactSpace (openOver (fourierLine k) (gmOpen k)).left :=
  openOver_compactSpace (fourierLine k) (gmOpen k)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
local instance : QuasiSeparatedSpace (openOver (fourierLine k) (gmOpen k)).left :=
  openOver_quasiSeparatedSpace (fourierLine k) (gmOpen k)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
local instance : IsOpenImmersion (openOverHom (fourierLine k) (gmOpen k)).left :=
  openOverHom_isOpenImmersion (fourierLine k) (gmOpen k)


/-- `[1] ⋙ (-)|_{T₀} ⋙ [-1] ≅ (-)|_{T₀}` on bounded constructible complexes on the line. -/
def originTraitShiftedRestrictionShiftIso :
    shiftFunctor Dᵇc((fourierLine k).left)⟦Λ⟧ (1 : ℤ) ⋙ originTraitShiftedRestriction k ℓ ≅
      localFourierSourceRestriction ℓ .zeroInfinity :=
  Functor.isoWhiskerRight
      ((boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι.commShiftIso (1 : ℤ))
      (L((endTraitToChart k .zero)^*⟦Λ⟧) ⋙ shiftFunctor _ (-1 : ℤ)) ≪≫
    Functor.isoWhiskerLeft (boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι
      (Functor.isoWhiskerRight (L((endTraitToChart k .zero)^*⟦Λ⟧).commShiftIso (1 : ℤ))
        (shiftFunctor _ (-1 : ℤ))) ≪≫
    Functor.isoWhiskerLeft ((boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι ⋙
        L((endTraitToChart k .zero)^*⟦Λ⟧))
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)) ≪≫
    Functor.rightUnitor _

/-- `L b^*` of a lisse sheaf placed in degree `0` is the pulled-back lisse sheaf in degree `0`,
for `b = puncturedEndToGm k .zero`, naturally. -/
def gmLisseComplexOriginPullbackIso :
    lisseComplexFunctor ℓ (openOver (fourierLine k) (gmOpen k)).left ⋙ (boundedConstructible _).ι ⋙
        L((puncturedEndToGm k .zero)^*⟦Λ⟧) ≅
      gmEndRestriction k ℓ .zero ⋙ lisseComplexFunctor ℓ (puncturedEnd k .zero) ⋙
        (boundedConstructible _).ι :=
  Functor.isoWhiskerLeft
      ((adicLisseSheaf ℓ (gmOpen k)).ι ⋙ (adicSheafEquivCondensedMod ℓ (gmOpen k)).functor)
      (Functor.isoWhiskerLeft (DerivedCategory.singleFunctor _ 0)
          (leftDerivedUpperStarIsoMapDerivedCategory Λ (puncturedEndToGm k .zero)) ≪≫
        ((puncturedEndToGm k .zero)^*⟦Λ⟧).mapDerivedCategorySingleFunctor 0) ≪≫
    Functor.isoWhiskerLeft (adicLisseSheaf ℓ (gmOpen k)).ι
      (Functor.isoWhiskerRight (adicUpperStarCompCondensedModIso ℓ (puncturedEndToGm k .zero)).symm
        (DerivedCategory.singleFunctor _ 0))

/-- The restriction of `j_!F[1]` to the origin trait, shifted by `[-1]`, is the extension by zero
of `F|η₀`, naturally in the lisse sheaf `F` on `𝔾_m`. -/
def gmZeroExtensionOriginIso :
    gmZeroExtensionFunctor k ℓ ⋙ shiftFunctor _ (1 : ℤ) ⋙ originTraitShiftedRestriction k ℓ ≅
      gmEndRestriction k ℓ .zero ⋙ originZeroExtensionInput k ℓ :=
  Functor.isoWhiskerLeft (gmZeroExtensionFunctor k ℓ) (originTraitShiftedRestrictionShiftIso k ℓ) ≪≫
    Functor.isoWhiskerLeft (lisseComplexFunctor ℓ (openOver (fourierLine k) (gmOpen k)).left)
      (Functor.isoWhiskerRight (boundedConstructibleOpenImmersionLowerShriekCompatibility Λ ℓ
        (openOverHom (fourierLine k) (gmOpen k))) L((endTraitToChart k .zero)^*⟦Λ⟧)) ≪≫
    Functor.isoWhiskerLeft
      (lisseComplexFunctor ℓ (openOver (fourierLine k) (gmOpen k)).left ⋙
        (boundedConstructible _).ι)
      (openLowerShriekBaseChangeIso (X := (gmOpen k : Scheme.{u})) (Z := affineLine k)
        (j := (gmOpen k).ι) Λ (isPullback_puncturedEndToGm_zero k)) ≪≫
    Functor.isoWhiskerRight (gmLisseComplexOriginPullbackIso k ℓ)
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧)

end ZeroExtension

section Shift

/-- `H⁻¹(K[1]) ≅ H⁰(K)` in a derived category. -/
def homologyFunctorShiftOneIso (C : Type*) [Category C] [Abelian C] [HasDerivedCategory C] :
    shiftFunctor (DerivedCategory C) (1 : ℤ) ⋙ DerivedCategory.homologyFunctor C (-1) ≅
      DerivedCategory.homologyFunctor C 0 :=
  (DerivedCategory.homologyFunctor C 0).shiftIso (1 : ℤ) (-1) 0 (by norm_num)

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- `𝓗⁻¹(K[1])|η_e ≅ 𝓗⁰(K)|η_e`, naturally in the bounded constructible complex `K` on the
line. -/
def lineEndCohomologyShiftIso (e : FourierEnd) :
    shiftFunctor Dᵇc((fourierLine k).left)⟦Λ⟧ (1 : ℤ) ⋙ lineEndCohomologyFunctor k ℓ e (-1) ≅
      lineEndCohomologyFunctor k ℓ e 0 := by
  haveI : IsNoetherian (affineLine k) := isNoetherian_left (fourierLine k)
  refine ((adicLisseSheaf ℓ (puncturedEnd k e)).fullyFaithfulι.whiskeringRight _).preimageIso ?_
  change shiftFunctor _ (1 : ℤ) ⋙
      (boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι ⋙
      DerivedCategory.homologyFunctor _ (-1) ⋙ (adicSheafEquivCondensedMod ℓ _).inverse ⋙
        adicUpperStar ℓ (puncturedEndToLine k e) ≅
    (boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι ⋙
      DerivedCategory.homologyFunctor _ 0 ⋙ (adicSheafEquivCondensedMod ℓ _).inverse ⋙
        adicUpperStar ℓ (puncturedEndToLine k e)
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι.commShiftIso (1 : ℤ)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (homologyFunctorShiftOneIso _) _)

/-- `𝓕ψ(K[1]) ≅ 𝓕ψ(K)[1]`, naturally in `K`: the transform before its final shift commutes with
shifts. -/
def arithmeticFourierShiftIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    shiftFunctor Dᵇc((fourierLine k).left)⟦Λ⟧ (1 : ℤ) ⋙
        boundedConstructibleArithmeticFourier k ℓ ψ ≅
      boundedConstructibleArithmeticFourier k ℓ ψ ⋙ shiftFunctor _ (1 : ℤ) := by
  let L := arithmeticFourierKernel k ℓ ψ
  let F := boundedConstructibleUpperStar Λ ℓ (fourierFirstProjection k) ⋙
    tensorRight L ⋙ boundedConstructibleLowerShriekOfCompactification ℓ
      (f := fourierSecondProjection k) (fourierProjectionCompactification k)
  let : (tensorRight L.obj).CommShift ℤ := DerivedCategory.commShiftTensorRight _ L.obj
  let : F.CommShift ℤ := by
    dsimp only [F]
    infer_instance
  exact Functor.isoWhiskerRight (F.commShiftIso (1 : ℤ)) (shiftFunctor _ (1 : ℤ))

/-- `𝓗⁻¹(𝓕ψ(j_!F[1]))|η'_∞' ≅ 𝓗⁰(𝓕ψ(j_!F))|η'_∞'`, naturally in the lisse sheaf `F` on `𝔾_m`. -/
def gmFourierShiftedDualInfinityIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    gmZeroExtensionFunctor k ℓ ⋙ shiftFunctor _ (1 : ℤ) ⋙
        boundedConstructibleArithmeticFourier k ℓ ψ ⋙
        lineEndCohomologyFunctor k ℓ .dualInfinity (-1) ≅
      gmFourierDualInfinityFunctor k ℓ ψ :=
  Functor.isoWhiskerLeft (gmZeroExtensionFunctor k ℓ)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (arithmeticFourierShiftIso k ℓ ψ)
        (lineEndCohomologyFunctor k ℓ .dualInfinity (-1)) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (boundedConstructibleArithmeticFourier k ℓ ψ)
        (lineEndCohomologyShiftIso k ℓ .dualInfinity))

end Shift

section Hypotheses

open ZeroObject

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- Tameness of a lisse sheaf on a punctured end trait is invariant under isomorphism. -/
theorem isTameEndLisse_of_iso {e : FourierEnd} {A B : LisseSheaf ℓ (puncturedEnd k e)} (i : A ≅ B)
    (h : IsTameEndLisse k ℓ B) : IsTameEndLisse k ℓ A := by
  intro σ hσ v
  apply (lisseStalkMap_bijective_of_isIso ℓ i.hom).1
  rw [lisseStalkMap_fieldMonodromy, h σ hσ]

variable (k ℓ) [Fintype k] [Fact (ringChar k ≠ ℓ)]

/-- For `F` lisse on `𝔾_m` and tame at `∞`, `𝓗⁻¹(j_!F[1])|η_∞` is tame. -/
theorem isTameEndLisse_zeroExtendedShift (F : LisseSheaf ℓ (gmOpen k))
    (hF : IsTameLisseAt k ℓ .infinity F) :
    IsTameEndLisse k ℓ
      ((lineEndCohomologyFunctor k ℓ .infinity (-1)).obj (zeroExtendedShift k ℓ F)) :=
  isTameEndLisse_of_iso
    (ObjectProperty.isoMk (adicLisseSheaf ℓ (puncturedEnd k .infinity))
      (X := (lineEndCohomologyFunctor k ℓ .infinity (-1)).obj (zeroExtendedShift k ℓ F))
      (Y := F.upperStar ℓ (puncturedEndToGm k .infinity))
      (nonempty_infinityEndSheaf_iso k ℓ zeroExtensionPullback F).some) hF

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- A triangle `G(0) ⟶ A ⟶ B ⟶ G(0)[1]` with zero outer arrows and invertible middle arrow is
distinguished, for any functor `G` preserving zero morphisms. -/
theorem triangle_mk_zero_mem_distTriang {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroObject C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (G : C ⥤ D) [G.PreservesZeroMorphisms] {A B : D} (f : A ≅ B) :
    Triangle.mk (0 : G.obj 0 ⟶ A) f.hom (0 : B ⟶ (G.obj 0) ⟦(1 : ℤ)⟧) ∈ distTriang D :=
  isomorphic_distinguished _ (contractible_distinguished₁ A) _
    (Triangle.isoMk _ _ ((G.map_isZero (isZero_zero C)).isoZero) (Iso.refl A) f.symm
      (by simp) (by simp) (by simp))

end Hypotheses

/-- **The transform of `j_!F` at `∞'` from the finite-origin phase** (Laumon (1987), (2.5.6),
second display, printed p. 169, from (2.3.3.1) (iii), (2.4.2.1) (i) and (2.5.3)).
`LocalFourierOriginPhaseLiftStatement`, at the universes of the category of lisse sheaves on
`𝔾_m` tame at `∞`, implies `LocalFourierZeroInfinityGlobalStatement`: for a nontrivial `ψ`,
every compatible system `S` and every lisse sheaf `F` on `𝔾_m` tame at `∞`,
`𝓗⁰(𝓕ψ(j_!F))|η'_∞'` lifts `F^(0,∞')(F|η₀)`, naturally in `F`. -/
def LocalFourierZeroInfinityGlobalReductionStatement : Prop :=
  LocalFourierOriginPhaseLiftStatement.{u, u + 2, u + 1} →
    LocalFourierZeroInfinityGlobalStatement.{u}

open ZeroObject in
/-- The finite-origin phase statement, applied on the lisse sheaves `F` on `𝔾_m` tame at `∞` to
`K = j_!F[1]`, `V = F|η₀` and the identification `q` of `gmZeroExtensionOriginIso`, with
`P = 0` in the triangle hypothesis, gives a lift on `F ↦ 𝓗⁻¹(𝓕ψ(j_!F[1]))|η'_∞'`; it is carried
to `F ↦ 𝓗⁰(𝓕ψ(j_!F))|η'_∞'` along `gmFourierShiftedDualInfinityIso`. -/
theorem localFourierZeroInfinityGlobalReduction :
    LocalFourierZeroInfinityGlobalReductionStatement.{u} := by
  intro hO k _ _ ℓ _ _ ψ hψ S
  let ι := (gmTameAtInfinity k ℓ).ι
  have h := hO k ℓ ψ hψ S (gmTameAtInfinity k ℓ).FullSubcategory
    (ι ⋙ gmZeroExtensionFunctor k ℓ ⋙ shiftFunctor _ (1 : ℤ)) (ι ⋙ gmEndRestriction k ℓ .zero)
    (Functor.whiskerLeft ι (gmZeroExtensionOriginIso k ℓ).hom)
    (fun X => isCurvePerverse_zeroExtendedShift k ℓ zeroExtensionPerverse X.obj)
    (fun X n => isAdicLisseSheaf_zeroExtendedShift_on_gm k ℓ X.obj n)
    (fun X => isTameEndLisse_zeroExtendedShift k ℓ X.obj X.property)
    (fun X => ⟨0, 0, 0, triangle_mk_zero_mem_distTriang
      L((endTraitBase k)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
      ((gmZeroExtensionOriginIso k ℓ).app X.obj)⟩)
  exact h.ofIso (Functor.isoWhiskerLeft ι (gmFourierShiftedDualInfinityIso k ℓ ψ))

end Langlands.Henniart.Laumon
