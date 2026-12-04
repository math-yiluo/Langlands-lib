import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.EndPointCharts
import Langlands.Correspondence.Laumon.FourierRanks
import Langlands.Correspondence.Laumon.LocalFourier
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedConservative
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection

/-! # Restriction of the shifted zero extension to the source traits -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

private theorem endTraitToChart_preimage_gmOpen :
    endTraitToChart k .zero ⁻¹ᵁ (gmOpen k).ι.opensRange =
      (puncturedEndToTrait k .zero).opensRange := by
  have hrange : Set.range (puncturedEndToTrait k .zero).base =
      (PrimeSpectrum.basicOpen (endUniformizer k .zero) :
        Set (PrimeSpectrum (endRing k))) :=
    PrimeSpectrum.localization_away_comap_range (endField k) (endUniformizer k .zero)
  ext x
  change endTraitToChart k .zero x ∈ (gmOpen k).ι.opensRange ↔
    x ∈ Set.range (puncturedEndToTrait k .zero).base
  rw [Scheme.Opens.opensRange_ι, gmOpen, endTraitToChart, Scheme.Hom.comp_apply,
    affineLine.isoSpecPolynomial_inv_mem_basicOpen_iff, Spec.map_apply, hrange]
  change endChartCoordinate k .zero Polynomial.X ∉ x.asIdeal ↔
    endUniformizer k .zero ∉ x.asIdeal
  rw [endChartCoordinate, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- The pullback of `𝔾_m ↪ 𝔸¹` to the origin trait is its punctured trait. -/
theorem isPullback_puncturedEndToGm_zero :
    IsPullback (puncturedEndToGm k .zero) (puncturedEndToTrait k .zero) (gmOpen k).ι
      (endTraitToChart k .zero) :=
  IsOpenImmersion.isPullback _ _ _ _
    (by
      rw [puncturedEndToTrait_comp_endTraitToChart_zero, puncturedEndToGm,
        IsOpenImmersion.lift_fac])
    (endTraitToChart_preimage_gmOpen k)

section Restriction

variable {k} [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (U : X.left.Opens) (F : ProEtale.LisseSheaf ℓ U)

/-- The underlying complex of `j_! F` is the derived extension by zero of the lisse complex. -/
private def zeroExtendedLisseObjIso :
    (zeroExtendedLisse k ℓ X U F).obj ≅
      D(((openOverHom X U).left)_!open⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (lisseComplex ℓ U F).obj :=
  (boundedConstructibleOpenImmersionLowerShriekCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
    (openOverHom X U)).app (lisseComplex ℓ U F)

/-- The derived restriction of the underlying complex of `j_! F` to `U` is the lisse complex. -/
private def zeroExtendedLisseUpperStarObjIso :
    L(((openOverHom X U).left)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (zeroExtendedLisse k ℓ X U F).obj ≅ (lisseComplex ℓ U F).obj :=
  ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
    (openOverHom X U)).app (zeroExtendedLisse k ℓ X U F)).symm ≪≫
    (boundedConstructible _).ι.mapIso (zeroExtendedLisseRestrictionIso k ℓ X U F)

end Restriction

section BaseChange

/- The generic base change below is stated with the coefficient monoid instance of the six-functor
library, so that its adjunctions and pullback comparisons are used without instance transport. -/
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

variable {k} [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- Pulling a degree-zero lisse complex back to a punctured end gives the complex of the
pulled-back lisse sheaf. -/
private def lisseComplex_puncturedEndIso (e : FourierEnd) (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    L((puncturedEndToGm k e)^*⟦Λ⟧).obj (lisseComplex ℓ (gmOpen k) F).obj ≅
      localFourierInput ℓ (F.upperStar ℓ (puncturedEndToGm k e)) :=
  leftDerivedUpperStarSingleIso Λ (puncturedEndToGm k e) _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((adicUpperStarCompCondensedModIso ℓ (puncturedEndToGm k e)).symm.app F.obj)

/-- Restricting `j_! F` from the affine line to the origin trait is extension by zero from the
punctured trait of the restriction of `F`. -/
private def zeroExtendedLisse_originTraitIso (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    L((endTraitToChart k .zero)^*⟦Λ⟧).obj
        (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F).obj ≅
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj
        (localFourierInput ℓ (F.upperStar ℓ (puncturedEndToGm k .zero))) :=
  L((endTraitToChart k .zero)^*⟦Λ⟧).mapIso
      (zeroExtendedLisseObjIso ℓ (fourierLine k) (gmOpen k) F) ≪≫
    eqToIso (Functor.comp_obj D(((gmOpen k).ι)_!open⟦Λ⟧) L((endTraitToChart k .zero)^*⟦Λ⟧)
      (lisseComplex ℓ (gmOpen k) F).obj).symm ≪≫
    (openLowerShriekBaseChangeIso Λ (isPullback_puncturedEndToGm_zero k)).app
      (lisseComplex ℓ (gmOpen k) F).obj ≪≫
    eqToIso (Functor.comp_obj L((puncturedEndToGm k .zero)^*⟦Λ⟧)
      D((puncturedEndToTrait k .zero)_!open⟦Λ⟧) (lisseComplex ℓ (gmOpen k) F).obj) ≪≫
    D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).mapIso (lisseComplex_puncturedEndIso ℓ .zero F)

set_option maxHeartbeats 600000 in
/-- The restriction of `j_! F[1]` to the origin trait is the shifted extension by zero
of the pullback of `F` to the punctured trait. -/
def zeroExtendedShift_originTraitIso (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    L((endTraitToChart k .zero)^*⟦Λ⟧).obj (zeroExtendedShift k ℓ F).obj ≅
      (D((puncturedEndToTrait k .zero)_!open⟦Λ⟧).obj
        (localFourierInput ℓ (F.upperStar ℓ (puncturedEndToGm k .zero)))) ⟦(1 : ℤ)⟧ :=
  L((endTraitToChart k .zero)^*⟦Λ⟧).mapIso
      (((boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι.commShiftIso
        (1 : ℤ)).app (zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F)) ≪≫
    (L((endTraitToChart k .zero)^*⟦Λ⟧).commShiftIso (1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (zeroExtendedLisse_originTraitIso ℓ F)

set_option maxHeartbeats 600000 in
/-- The restriction of `j_! F[1]` to the punctured infinity trait is the shifted complex of
the pulled-back lisse sheaf. -/
def zeroExtendedShift_puncturedInfinityIso (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    L((puncturedEndToLine k .infinity)^*⟦Λ⟧).obj (zeroExtendedShift k ℓ F).obj ≅
      (localFourierInput ℓ (F.upperStar ℓ (puncturedEndToGm k .infinity))) ⟦(1 : ℤ)⟧ := by
  let b := puncturedEndToGm k .infinity
  let M := zeroExtendedLisse k ℓ (fourierLine k) (gmOpen k) F
  let G := L((puncturedEndToLine k .infinity)^*⟦Λ⟧)
  have hb : b ≫ (gmOpen k).ι = puncturedEndToLine k .infinity := by
    simp only [b, puncturedEndToGm, IsOpenImmersion.lift_fac]
  exact G.mapIso (((boundedConstructible (condensedRingObj Λ (fourierLine k).left)).ι.commShiftIso (1 : ℤ)).app M) ≪≫
    (G.commShiftIso (1 : ℤ)).app M.obj ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso
      ((leftDerivedUpperStarCompOfEq Λ hb).app M.obj ≪≫
        L((b)^*⟦Λ⟧).mapIso (zeroExtendedLisseUpperStarObjIso ℓ (fourierLine k) (gmOpen k) F) ≪≫
        lisseComplex_puncturedEndIso ℓ .infinity F)

end Langlands.Henniart.Laumon
