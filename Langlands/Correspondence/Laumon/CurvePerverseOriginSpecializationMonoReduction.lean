import Langlands.Correspondence.Laumon.CurvePerverseOriginSpecializationMonoReductionStatement
import Langlands.Correspondence.Laumon.TraitClosedPullbackSpecialization
import Langlands.Correspondence.Laumon.TraitGenericFibreComparisonIso
import Langlands.Correspondence.Laumon.TraitSpecializationLocalization
import Langlands.Correspondence.Laumon.TraitSpecializationFibres
import Langlands.Correspondence.Laumon.StationaryPhaseNearbyExchange
import Langlands.Correspondence.Laumon.EndTraitBoundary
import Langlands.Correspondence.Laumon.PointStalkDetection
import Langlands.Correspondence.Laumon.FourierFiniteGenericPoint
import Langlands.Correspondence.Laumon.PointStalkPullbackShift
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelUpperStarComp
import WeilConjectures.SixFunctors.ProEtale.Adic.ClosedImmersion

/-!
# Specialization at the origin from the vanishing-cycle degree

This file proves `CurvePerverseOriginSpecializationMonoReductionStatement`:
`PerverseFiniteTraitVanishingDegreeStatement` implies
`CurvePerverseOriginSpecializationMonoStatement` (Laumon 1987, (2.3.2), printed pp. 159–160).

For a curve-perverse `K` on the affine line with origin restriction `K_T`, the vanishing of the
degree `−2` stalk of the identity-chart vanishing cycles of `K_T` at the geometric closed point
forces the vanishing of `𝓗⁻²` of the generic cone of the specialization map `s` of `K_T`. The
stalk is identified with the derived sections of the generic cone on the geometric generic fibre,
and these detect the cohomology sheaves on the generic point `η`. The long exact cohomology
sequence of the generic restriction of the cone triangle of `s` then makes `𝓗⁻¹` of the generic
specialization map a monomorphism.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The henselian trait of the affine line at the rational point `0` is the origin end trait. -/
theorem finiteFourierTargetTrait_self_zero :
    finiteFourierTargetTrait k k 0 = endTraitToChart k .zero := by
  unfold finiteFourierTargetTrait endTraitToChart endChartCoordinate
  congr 3
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp
  · simp [endUniformizer]

section AdicDetection

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Pullback along a quasi-compact surjection detects zero modules.** A sheaf of
`ℚ̄_ℓ`-modules on `Y` vanishes when its pullback along a quasi-compact surjective morphism
`g : W ⟶ Y` does: transported to `ℓ`-adic sheaves, this is
`AlgebraicGeometry.ProEtale.isZero_of_forall_isZero_adicUpperStar`. -/
theorem isZero_of_isZero_upperStar_of_surjective {W Y : Scheme.{u}} (g : W ⟶ Y) [QuasiCompact g]
    (hg : Function.Surjective g.base)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab)
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y))
    (h : IsZero ((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M)) : IsZero M := by
  have h₁ : IsZero ((g)^*ᵃ[ℓ].obj ((adicSheafEquivCondensedMod ℓ Y).inverse.obj M)) :=
    ((adicSheafEquivCondensedMod ℓ W).inverse.map_isZero h).of_iso
      ((upperStarCondensedModInverseIso ℓ g).app M).symm
  have h₂ := isZero_of_forall_isZero_adicUpperStar (κ := PUnit.{1}) (fun _ ↦ g)
    (fun x ↦ ⟨PUnit.unit, hg x⟩) _ fun _ ↦ h₁
  exact ((adicSheafEquivCondensedMod ℓ Y).functor.map_isZero h₂).of_iso
    ((adicSheafEquivCondensedMod ℓ Y).counitIso.app M).symm

end AdicDetection

section Bridge

variable {k} [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The stalk at the geometric closed point of the identity-chart vanishing cycles of `K`
controls the derived sections of the generic cone of specialization on the geometric generic
fibre. -/
theorem isZero_traitGenericFibreCohomology_of_isZero_vanishingCycles
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (endTrait k .zero)) Ab)
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (endTrait k .zero))))
    (hK : boundedConstructible
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (endTrait k .zero)) K)
    (h : IsIso (traitSectionsRestriction (Profinite.padicAlgClRingObj ℓ) K)) (n : ℤ)
    (hΦ : IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (𝟙 (endTrait k .zero))
      (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k)
        (𝟙 (endTrait k .zero)) K) (traitStrictClosedPoint (k := k)) n)) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      (traitGenericFibreComplex (Profinite.padicAlgClRingObj ℓ)
        (traitSpecializationGenericCone (Profinite.padicAlgClRingObj ℓ) K h))) := by
  have h₀ := isIso_traitSpecializationExtension_of_isCompl (Profinite.padicAlgClRingObj ℓ)
    (isCompl_endClosedPoint_puncturedEndToTrait k .zero) K h
  have e₁ := isIso_chartConeMaps_map_traitSpecializationQuotient ℓ K hK h h₀
  have h₁ := hΦ.of_iso (pointStalkCohomologyMapIso _ _ (@asIso _ _ _ _ _ e₁) _ n).symm
  have h₂ := isIso_chartVanishingTriangle_mor₂_of_isZero (Profinite.padicAlgClRingObj ℓ)
    (ι := endStrictRingHom k) (𝟙 (endTrait k .zero)) _
    (isZero_strictSpecialPullback_openImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ)
      (traitSpecializationGenericCone (Profinite.padicAlgClRingObj ℓ) K h))
  have h₃ := h₁.of_iso (pointStalkCohomologyMapIso _ _ (@asIso _ _ _ _ _ h₂) _ n)
  have h₄ := isIso_traitGenericFibreComparison (Profinite.padicAlgClRingObj ℓ)
    (traitSpecializationGenericCone (Profinite.padicAlgClRingObj ℓ) K h)
  exact h₃.of_iso ((DerivedCategory.homologyFunctor _ n).mapIso (@asIso _ _ _ _ _ h₄))

omit [Finite k] [Fact (ringChar k ≠ ℓ)] in
/-- The map `Spec Ω → η` of the separable closure of the generic point is surjective. -/
theorem endGenericClosurePoint_surjective :
    Function.Surjective (Spec.map (CommRingCat.ofHom
      (algebraMap (endField k) (endGenericClosure k)))).base :=
  fun _ ↦ ⟨default, Subsingleton.elim _ _⟩

omit [Finite k] [Fact (ringChar k ≠ ℓ)] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The geometric generic fibre detects cohomology on `η`.** For a bounded constructible
complex `C` on the generic point `η` of the origin trait, the `n`-th cohomology sheaf of `C`
vanishes when the `n`-th cohomology of its coefficient complex `RΓ(η̄, C)` on the geometric
generic fibre does. -/
theorem isZero_homology_of_isZero_traitGenericFibreCohomology
    (C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (puncturedEnd k .zero))
      Ab) (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (puncturedEnd k .zero))))
    (hC : boundedConstructible
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (puncturedEnd k .zero)) C) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ n).obj
      (traitGenericFibreComplex (Profinite.padicAlgClRingObj ℓ) C))) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj C) := by
  let g : Spec (.of (endGenericClosure k)) ⟶ puncturedEnd k .zero :=
    Spec.map (CommRingCat.ofHom (algebraMap (endField k) (endGenericClosure k)))
  have hag : (finiteFourierTargetGenericFibreIso k).hom ≫ g = traitGeometricGenericPoint k := rfl
  have h₁ : IsZero (pointSectionsCohomology (Profinite.padicAlgClRingObj ℓ)
      (L((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj C) n) :=
    h.of_iso ((DerivedCategory.homologyFunctor _ n).mapIso
      ((rightDerivedLowerStarCompCoefficientSectionsIso (Profinite.padicAlgClRingObj ℓ)
          (toSpecZ (traitNearbyGeneric (endStrictRingHom k) (𝟙 (endTrait k .zero))))).app _ ≪≫
        (condensedRingCoefficientSections (Profinite.padicAlgClRingObj ℓ)
          (traitNearbyGeneric (endStrictRingHom k) (𝟙 (endTrait k .zero)))).rightDerivedFunctor.mapIso
          ((leftDerivedUpperStarCompOfEq (Profinite.padicAlgClRingObj ℓ) hag).app C) ≪≫
        derivedCoefficientSectionsUpperStarIsoOfIsIso (Profinite.padicAlgClRingObj ℓ)
          (finiteFourierTargetGenericFibreIso k).hom _ ≪≫
        ((rightDerivedLowerStarCompCoefficientSectionsIso (Profinite.padicAlgClRingObj ℓ)
          (toSpecZ (Spec (.of (endGenericClosure k))))).app _).symm)).symm
  have h₂ := isZero_homology_of_isZero_pointSectionsCohomology ℓ (F := endGenericClosure k)
    (Field.toIsField _) (IsField.isSepClosed_toField (hs := IsSepClosure.sep_closed (endField k)))
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ g C hC) n h₁
  have : IsAffineHom g := isAffineHom_of_isAffine g
  have : QuasiCompact g := inferInstance
  exact isZero_of_isZero_upperStar_of_surjective ℓ g (endGenericClosurePoint_surjective (k := k)) _
    (h₂.of_iso ((leftDerivedUpperStarHomologyIso _ g n).app C))

end Bridge

/-- **The perverse trait vanishing at the origin, on the origin end trait.**
`PerverseFiniteTraitVanishingDegreeStatement` at the rational point `0` of the affine line,
transported along `finiteFourierTargetTrait_self_zero`: the degree `n ≠ -1` stalks at the
geometric closed point of the identity-chart vanishing cycles of the pullback of `K` along
`endTraitToChart k .zero` vanish. The codomain of `endTraitToChart k .zero` is written as
`(fourierLine k).left` here, as in `PerverseFiniteTraitVanishingDegreeStatement`. -/
theorem isZero_endTraitVanishingCycles_of_perverseFiniteTraitVanishingDegree
    (hP : PerverseFiniteTraitVanishingDegreeStatement.{u})
    (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (n : ℤ) (hn : n ≠ -1) :
    IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
      (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k)
        (𝟙 (Spec (.of (endRing k))))
        (L((show Spec (.of (endRing k)) ⟶ (fourierLine k).left from
          endTraitToChart k .zero)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K.obj))
      (finiteFourierTargetPoint k) n) := by
  rw [show (show Spec (.of (endRing k)) ⟶ (fourierLine k).left from endTraitToChart k .zero) =
    finiteFourierTargetTrait k k 0 from (finiteFourierTargetTrait_self_zero k).symm]
  exact hP k ℓ k 0 K hK n hn

/-- The vanishing-cycle stalk of the pullback of `K` along `endTraitToChart k .zero`, with
codomain written `(fourierLine k).left`, is that of the origin restriction
`localFourierOriginRestriction ℓ K`, whose codomain is written `affineLine k`; the two are
definitionally equal. -/
theorem isZero_originVanishingCycles_of_isZero_endTraitVanishingCycles (k : Type u) [Field k]
    [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ)
    (hΦ : IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
      (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k)
        (𝟙 (Spec (.of (endRing k))))
        (L((show Spec (.of (endRing k)) ⟶ (fourierLine k).left from
          endTraitToChart k .zero)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K.obj))
      (finiteFourierTargetPoint k) n)) :
    IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (𝟙 (endTrait k .zero))
      (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k)
        (𝟙 (endTrait k .zero)) (localFourierOriginRestriction ℓ K))
      (traitStrictClosedPoint (k := k)) n) := hΦ

/-- The degree `n ≠ -1` stalks at the geometric closed point of the identity-chart vanishing
cycles of the restriction `K_T` of `K` to the origin trait vanish, by
`PerverseFiniteTraitVanishingDegreeStatement` at the rational point `0` of the affine line. -/
theorem isZero_originVanishingCycles_of_perverseFiniteTraitVanishingDegree
    (hP : PerverseFiniteTraitVanishingDegreeStatement.{u})
    (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K))
    (n : ℤ) (hn : n ≠ -1) :
    IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (𝟙 (endTrait k .zero))
      (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k)
        (𝟙 (endTrait k .zero)) (localFourierOriginRestriction ℓ K))
      (traitStrictClosedPoint (k := k)) n) := by
  exact isZero_originVanishingCycles_of_isZero_endTraitVanishingCycles k ℓ K n
    (isZero_endTraitVanishingCycles_of_perverseFiniteTraitVanishingDegree hP k ℓ K hK n hn)

/-- **Specialization at the origin is injective on `𝓗⁻¹` once the perverse trait vanishing
holds.** `PerverseFiniteTraitVanishingDegreeStatement` at the rational point `0` of the affine
line gives the vanishing of the degree `−2` stalk of the vanishing cycles of `K_T`, hence of the
degree `−2` cohomology of the generic cone of specialization; the long exact cohomology sequence
then makes `𝓗⁻¹` of the generic specialization map a monomorphism. -/
theorem curvePerverseOriginSpecializationMonoReduction :
    CurvePerverseOriginSpecializationMonoReductionStatement.{u} := by
  intro hP k _ _ ℓ _ _ K hK h
  have hKT : boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (endTrait k .zero)) (localFourierOriginRestriction ℓ K) :=
    boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ K.obj K.property
  let T := (L((puncturedEndToTrait k .zero)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).mapTriangle.obj
    (traitSpecializationCone (Profinite.padicAlgClRingObj ℓ) (localFourierOriginRestriction ℓ K) h)
  have hT : T ∈ distTriang _ :=
    (L((puncturedEndToTrait k .zero)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).map_distinguished _
      (chosenCoconeTriangle_distinguished _)
  have hC : IsZero ((DerivedCategory.homologyFunctor _ (-2)).obj T.obj₃) :=
    isZero_homology_of_isZero_traitGenericFibreCohomology ℓ _
      (boundedConstructible_traitSpecializationGenericCone ℓ _ hKT h) (-2)
      (isZero_traitGenericFibreCohomology_of_isZero_vanishingCycles ℓ _ hKT h (-2)
        (isZero_originVanishingCycles_of_perverseFiniteTraitVanishingDegree hP k ℓ K hK (-2)
          (by norm_num)))
  exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (-2) (-1) rfl).2
    (hC.eq_of_src _ _)

end Langlands.Henniart.Laumon
