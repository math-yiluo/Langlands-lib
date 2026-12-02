import Langlands.AbelianScheme.CurveAbelDifference
import Langlands.AbelianScheme.CurveAbelDifferenceSections
import Langlands.AlgebraicGeometry.Modules.RelativeAbelianSheafCohomologyMap
import Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityProof
import WeilConjectures.AlgebraicGeometry.FieldPointFactorsThroughClosedImmersion

/-! # Lifting divisors on a smooth proper curve -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry Scheme
open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.SchemeModule
open scoped AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme.CurveAbelDifference

/-- The field point as an object of the slice over the field. -/
abbrev fieldTest (k : Type u) [Field k] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))

@[simp]
theorem fieldTest_hom (k : Type u) [Field k] : (fieldTest k).hom = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _
  simp

/-- The augmentation in the slice over the field. -/
def dualNumberTestι (k : Type u) [Field k] : fieldTest k ⟶ Picard.dualNumberTest k :=
  Over.homMk (Picard.dualNumberAugmentation k) (by
    rw [fieldTest_hom]
    exact Picard.dualNumberAugmentation_comp_dualNumberProjection)

/-- The structure retraction of the dual-number test scheme. -/
def dualNumberTestπ (k : Type u) [Field k] : Picard.dualNumberTest k ⟶ fieldTest k :=
  Over.homMk (Picard.dualNumberProjection k) (by rw [fieldTest_hom, Category.comp_id]; rfl)

@[simp]
theorem dualNumberTestι_comp_π (k : Type u) [Field k] :
    dualNumberTestι k ≫ dualNumberTestπ k = 𝟙 (fieldTest k) := by
  apply Over.OverMorphism.ext
  exact Picard.dualNumberAugmentation_comp_dualNumberProjection

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c]

private theorem abelClass_degree_fieldTest {d : ℕ}
    (D : (hilbertPresheaf c d).obj (.op (fieldTest k))) :
    let : (pullback c (fieldTest k).hom).Over (Spec (.of k)) :=
      ⟨pullback.snd c (fieldTest k).hom⟩
    (D.1.toModulesᵛ).degree k = d := by
  let : (pullback c (fieldTest k).hom).Over (Spec (.of k)) :=
    ⟨pullback.snd c (fieldTest k).hom⟩
  have h := abelClass_mem c D k (𝟙 (fieldTest k))
  rw [picardFibreDegree, baseChangeMap_id, Pic.map_id] at h
  exact (Modules.degree_congr k (abelClassIso c D)).symm.trans h

omit [SmoothOfRelativeDimension 1 c] [IsProper c] in
private theorem arithmeticGenus_fieldTest (hProper : IsProper c) :
    let : (pullback c (fieldTest k).hom).Over (Spec (.of k)) :=
      ⟨pullback.snd c (fieldTest k).hom⟩
    let : C.Over (Spec (.of k)) := ⟨c⟩
    arithmeticGenus k (pullback c (fieldTest k).hom) = arithmeticGenus k C := by
  let : C.Over (Spec (.of k)) := ⟨c⟩
  have : IsProper (C ↘ Spec (.of k)) := hProper
  exact arithmeticGenus_pullback (k := k) (X := C) k

private theorem isZero_relativeCohomology_of_degree {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [GlobalSectionsBijective k X] (M : X.Modules) [M.IsInvertible]
    (hdeg : 2 * (arithmeticGenus k X : ℤ) - 1 ≤ M.degree k)
    (n : ℕ) (hn : 0 < n) :
    IsZero ((relativeCohomology f n).obj M) := by
  have hs : Subsingleton (M.H n) := by
    by_cases h : n = 1
    · subst n
      have := Modules.finiteDimensional_H (M := M) k 1
      exact (Module.finrank_zero_iff (R := k)).1
        (Modules.finrankH_one_eq_zero_of_degree M hdeg)
    · have := Modules.IsInvertible.isQuasicoherent M
      exact Modules.subsingleton_H_of_two_le k M (by omega)
  rw [ModuleCat.isZero_iff_subsingleton]
  let e : M.H n ≃+ ((relativeCohomology f n).obj M) :=
    Modules.AbelianSheafComparison.relativeHAddEquiv f M n
  exact e.symm.toEquiv.subsingleton

private theorem zeroLocus_comap_eq_of_sectionLift {X Y : Scheme.{u}} (i : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules} [SheafOfModules.IsInvertible M]
    [SheafOfModules.IsInvertible N] (e : (Modules.pullback i).obj M ≅ N)
    (s : GlobalSections M) (σ : 𝟙_ Y.Modules ⟶ N)
    (hs : pullbackSection i M s = (sectionHomEquiv _).symm (σ ≫ e.inv)) :
    (Modules.Hom.zeroLocus (sectionHom M s)).comap i = σ.zeroLocus := by
  have : (structureModule X).IsInvertible := Modules.isInvertible_tensorUnit
  have : (structureModule Y).IsInvertible := Modules.isInvertible_tensorUnit
  have := Modules.IsInvertible.sheafOfModules_isInvertible (structureModule X)
  have := Modules.IsInvertible.sheafOfModules_isInvertible (structureModule Y)
  have he := SheafOfModules.IsInvertible.pullback (M := M) (g := i) inferInstance
  have hu := SheafOfModules.IsInvertible.pullback (M := structureModule X) (g := i) inferInstance
  rw [Modules.Hom.comap_zeroLocus]
  apply Modules.Hom.zeroLocus_eq_of_arrowIso
  let e₀ := Langlands.Scheme.Modules.pullbackUnitIso i
  refine Arrow.isoMk e₀ e ?_
  have hσ : pullbackSectionHom i M s = σ ≫ e.inv := by
    rw [← sectionHom_pullbackSection, hs]
    exact (sectionHomEquiv _).apply_symm_apply _
  rw [pullbackSectionHom] at hσ
  change e₀.inv ≫ (Modules.pullback i).map (sectionHom M s) = σ ≫ e.inv at hσ
  change e₀.hom ≫ σ = (Modules.pullback i).map (sectionHom M s) ≫ e.hom
  have : Epi e₀.inv := inferInstanceAs (Epi (Langlands.Scheme.Modules.pullbackUnitIso i).inv)
  rw [← cancel_epi e₀.inv, Iso.inv_hom_id_assoc, ← Category.assoc, hσ, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem finiteFlat_zeroLocus_of_reduction
    {X' X : Scheme.{u}} {p : X' ⟶ Spec (.of (DualNumber k))} {q : X ⟶ Spec (.of k)}
    [SmoothOfRelativeDimension 1 p] [IsProper p] {i : X ⟶ X'}
    (h : IsPullback i q p (Picard.dualNumberAugmentation k))
    {I : X'.IdealSheafData} (hI : I.IsLocallyPrincipal)
    (hD : (I.comap i).IsInvertible) (hDflat : Flat ((I.comap i).subschemeι ≫ q)) :
    I.IsInvertible ∧ IsFinite (I.subschemeι ≫ p) ∧ Flat (I.subschemeι ≫ p) ∧
      LocallyOfFinitePresentation (I.subschemeι ≫ p) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have hfib (t : Spec (.of (DualNumber k))) : (I.comap (p.fiberι t)).IsInvertible := by
    obtain ⟨t₀, ht₀⟩ := Scheme.Hom.surjective (Picard.dualNumberAugmentation k) t
    let a := (Spec (.of (DualNumber k))).fromSpecResidueField t
    obtain ⟨b, hb, -⟩ := (field_point_factors_through_closed_immersion
      (Picard.dualNumberAugmentation k) a t₀ (by
        exact (Scheme.fromSpecResidueField_apply _ _).trans ht₀.symm)).1
    have hcomp : p.fiberι t ≫ p =
        (p.fiberToSpecResidueField t ≫ b) ≫ Picard.dualNumberAugmentation k := by
      rw [Category.assoc, hb]
      exact p.fiber_fac t
    let j := h.lift (p.fiberι t) (p.fiberToSpecResidueField t ≫ b) hcomp
    have hj : j ≫ i = p.fiberι t := h.lift_fst _ _ _
    have hjq : j ≫ q = p.fiberToSpecResidueField t ≫ b := h.lift_snd _ _ _
    have hp : IsPullback j (p.fiberToSpecResidueField t) q b := by
      apply IsPullback.of_right ?_ hjq h
      rw [hj, hb]
      exact IsPullback.of_hasPullback p a
    rw [← hj, IdealSheafData.comap_comp]
    exact hD.comap_of_isPullback hDflat hp
  obtain ⟨hInv, hFlat⟩ := hI.isInvertible_and_flat p hfib
  obtain ⟨hFin, hFP⟩ := hInv.isFinite_and_locallyOfFinitePresentation p hFlat
  exact ⟨hInv, hFin, hFlat, hFP⟩

/-- A degree-`d` divisor on the curve lifts to any first-order deformation of its
Abel class when `d` is at least `2g - 1`. -/
theorem exists_hilbertLift [GeometricallyIntegral c] {d : ℕ}
    (hd : let : C.Over (Spec (.of k)) := ⟨c⟩
      2 * arithmeticGenus k C - 1 ≤ d)
    (D : (hilbertPresheaf c d).obj (.op (fieldTest k)))
    (L : Pic (pullback c (Picard.dualNumberTest k).hom))
    (hL : Pic.map (baseChangeMap c (dualNumberTestι k)) L = abelClass c D) :
    ∃ D' : (hilbertPresheaf c d).obj (.op (Picard.dualNumberTest k)),
      (hilbertPresheaf c d).map (dualNumberTestι k).op D' = D ∧ abelClass c D' = L := by
  let C₀ := pullback c (fieldTest k).hom
  let Cε := pullback c (Picard.dualNumberTest k).hom
  let q : C₀ ⟶ (fieldTest k).left := pullback.snd c (fieldTest k).hom
  let p : Cε ⟶ (Picard.dualNumberTest k).left := pullback.snd c (Picard.dualNumberTest k).hom
  let i : C₀ ⟶ Cε := baseChangeMap c (dualNumberTestι k)
  have h : IsPullback i q p (Picard.dualNumberAugmentation k) :=
    isPullback_baseChangeMap c (dualNumberTestι k)
  let : C₀.Over (Spec (.of k)) := ⟨q⟩
  have hsmooth := smoothOfRelativeDimension_isStableUnderBaseChange 1
  have : SmoothOfRelativeDimension 1 p := hsmooth.of_isPullback
    (IsPullback.of_hasPullback c (Picard.dualNumberTest k).hom) ‹_›
  have : IsProper p := inferInstanceAs (IsProper (pullback.snd c (Picard.dualNumberTest k).hom))
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k)) := hsmooth.of_isPullback h ‹_›
  have : IsProper (C₀ ↘ Spec (.of k)) := MorphismProperty.of_isPullback h ‹IsProper p›
  have : GeometricallyIntegral (C₀ ↘ Spec (.of k)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback c (fieldTest k).hom) ‹_›
  have : GlobalSectionsBijective k C₀ := .of_geometricallyIntegral
  let M : Cε.Modules := (fromSkeleton _).obj L.val
  have : SheafOfModules.IsInvertible M := Pic.isInvertible L
  let B : Picard.LineBundle Cε :=
    ⟨M, (Picard.isLocallyFreeRankOne_iff_isInvertible M).2 ‹_›⟩
  let e : (Modules.pullback i).obj M ≅ D.1.toModulesᵛ :=
    (fromSkeletonToSkeletonIso _).symm ≪≫
      eqToIso (congrArg (fun A : Pic C₀ ↦ (fromSkeleton _).obj A.val) hL) ≪≫ abelClassIso c D
  have : SheafOfModules.IsInvertible ((Modules.pullback i).obj M) :=
    SheafOfModules.IsInvertible.pullback (g := i) ‹_›
  have : Modules.IsInvertible ((Modules.pullback i).obj M) := .of_sheafOfModules _
  have hdeg : 2 * (arithmeticGenus k C₀ : ℤ) - 1 ≤ ((Modules.pullback i).obj M).degree k := by
    let : C.Over (Spec (.of k)) := ⟨c⟩
    rw [Modules.degree_congr k e, abelClass_degree_fieldTest c D]
    have hg : arithmeticGenus k C₀ = arithmeticGenus k C :=
      arithmeticGenus_fieldTest c inferInstance
    rw [hg]
    change 2 * arithmeticGenus k C - 1 ≤ d at hd
    omega
  have hlift := surjective_pullbackSection_dualNumber h B
    (isZero_relativeCohomology_of_degree q ((Modules.pullback i).obj M) hdeg)
  obtain ⟨σ₀, hσ₀⟩ := D.2.isInvertible.exists_zeroLocus_eq
  obtain ⟨s, hs⟩ := hlift ((sectionHomEquiv _).symm (σ₀ ≫ e.inv))
  let σ : 𝟙_ Cε.Modules ⟶ M := sectionHom M s
  have : (𝟙_ Cε.Modules).IsInvertible := Modules.isInvertible_tensorUnit
  have := Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ Cε.Modules)
  have : (D.1.toModulesᵛ).IsInvertible :=
    D.2.isInvertible.isInvertible_dual_toModules
  have := Modules.IsInvertible.sheafOfModules_isInvertible (D.1.toModulesᵛ)
  let I := Modules.Hom.zeroLocus σ
  have hI : I.comap i = D.1 := (zeroLocus_comap_eq_of_sectionLift i e s σ₀ hs).trans hσ₀
  obtain ⟨hInv, hFin, hFlat, hFP⟩ := finiteFlat_zeroLocus_of_reduction h
    (Modules.Hom.isLocallyPrincipal_zeroLocus σ) (hI ▸ D.2.isInvertible)
      (hI ▸ D.2.2.1)
  have hRank (t : (Picard.dualNumberTest k).left) : (I.subschemeι ≫ p).finrank t = d := by
    have hsq : IsPullback ((I.comapIso i).hom ≫ pullback.snd _ _)
        ((I.comap i).subschemeι ≫ q) (I.subschemeι ≫ p) (Picard.dualNumberAugmentation k) :=
      ((IsPullback.of_hasPullback i I.subschemeι).flip.paste_vert h).of_iso'
        (I.comapIso i) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    obtain ⟨t₀, rfl⟩ := Scheme.Hom.surjective (Picard.dualNumberAugmentation k) t
    exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq t₀).symm.trans
      (hI ▸ D.2.2.2.2 t₀)
  let D' : (hilbertPresheaf c d).obj (.op (Picard.dualNumberTest k)) :=
    ⟨I, hFin, hFlat, hFP, hRank⟩
  refine ⟨D', Subtype.ext hI, ?_⟩
  obtain ⟨e'⟩ := Modules.Hom.nonempty_iso_dual_toModules_tensorObj σ hInv
  exact Pic.eq_iff_nonempty_iso.2 ⟨abelClassIso c D' ≪≫ (e' ≪≫ ρ_ _).symm⟩

end Langlands.AbelianScheme.CurveAbelDifference
