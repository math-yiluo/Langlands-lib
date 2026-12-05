import Langlands.Correspondence.Laumon.FourierFiniteCycles
import Langlands.Correspondence.Laumon.ClosedSupportStalk
import WeilConjectures.AlgebraicGeometry.Sites.ArtinVanishing.ProjectiveLine
import WeilConjectures.AlgebraicGeometry.Sites.ArtinVanishing.Infinity

/-!
# The closed complement on the finite Fourier chart

The lift of the section at infinity to the geometric special fibre is complementary
to the affine source open. This gives restriction to the stalk at infinity for complexes
supported on that section.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] {κ : Type u} [Field κ] [Algebra k κ] (a : κ)

local notation "p" => finiteFourierProjection k
local notation "b" => finiteFourierTargetTrait k κ a
local notation "q" => fourierChartSpecialToArithmetic p b
local notation "bₛ" => strictTraitSpecialPoint κ ≫ fourierStrictTargetMap b
local notation "z" => pullback.snd (fourierStrictProjection p b) (strictTraitSpecialPoint κ)

/-- The special fibre of the strict finite chart is the base change to the geometric special
point of the original projective-line projection. -/
theorem isPullback_finiteFourierChartSpecialToArithmetic : IsPullback q z p bₛ :=
  (IsPullback.of_hasPullback (fourierStrictProjection p b) (strictTraitSpecialPoint κ)).paste_horiz
    ((IsPullback.of_hasPullback (fourierTraitProjection p b)
      (Spec.map (CommRingCat.ofHom (endStrictRingHom κ)))).paste_horiz
      (IsPullback.of_hasPullback p b))

set_option maxHeartbeats 1200000 in
/-- The pullback of the infinity section along the map from the geometric special fibre is
the rational point at infinity. -/
theorem isPullback_finiteFourierInfinityStrictPoint :
    IsPullback bₛ (finiteFourierInfinityStrictPoint k a) (finiteFourierInfinity k) q := by
  have hz : finiteFourierInfinityStrictPoint k a ≫ z = 𝟙 _ := pullback.lift_snd _ _ _
  have hq : bₛ ≫ finiteFourierInfinity k = finiteFourierInfinityStrictPoint k a ≫ q := by
    change bₛ ≫ finiteFourierInfinity k =
      finiteFourierInfinityStrictPoint k a ≫ pullback.fst (fourierStrictProjection p b)
        (strictTraitSpecialPoint κ) ≫
        strictChartProjection (endStrictRingHom κ) (fourierTraitProjection p b) ≫ pullback.fst p b
    simp only [finiteFourierInfinityStrictPoint, rationalStrictChartPoint,
      strictChartProjection, pullback.lift_fst_assoc, finiteFourierInfinityPoint,
      finiteFourierInfinitySection, Category.assoc, fourierStrictTargetMap]
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      strictResidue_comp_endStrictRingHom]
    rw [pullback.lift_fst]
  have h : IsPullback bₛ (finiteFourierInfinityStrictPoint k a ≫ z)
      (finiteFourierInfinity k ≫ p) bₛ := by
    rw [hz, finiteFourierInfinity_comp]
    exact IsPullback.of_id_snd
  exact h.of_bot hq (isPullback_finiteFourierChartSpecialToArithmetic k a)

instance isClosedImmersion_finiteFourierInfinityStrictPoint :
    IsClosedImmersion (finiteFourierInfinityStrictPoint k a) :=
  MorphismProperty.of_isPullback (isPullback_finiteFourierInfinityStrictPoint k a)
    (show IsClosedImmersion (finiteFourierInfinity k) from
      inferInstanceAs (IsClosedImmersion (ProjectiveLine.infinity (affineLine k))))

private theorem opensRange_fourierProjectionCompactification :
    (fourierProjectionCompactification k).i.opensRange =
      (ProjectiveLine.affineChart (affineLine k)).opensRange := by
  exact Scheme.Hom.opensRange_comp_of_isIso (fourierPlaneIsoRelativeLine k).hom
    (ProjectiveLine.affineChart (affineLine k))

/-- The point at infinity and the affine source chart have complementary images. -/
theorem isCompl_finiteFourierInfinityStrictPoint_affineSpecialOpen :
    IsCompl (Set.range (finiteFourierInfinityStrictPoint k a).base)
      (Set.range (finiteFourierAffineSpecialOpen k a).ι.base) := by
  let h := isPullback_finiteFourierInfinityStrictPoint k a
  have hRange : Set.range (finiteFourierInfinityStrictPoint k a).base =
      q ⁻¹' Set.range (finiteFourierInfinity k).base := by
    rw [← h.isoPullback_hom_snd]
    change Set.range (pullback.snd (finiteFourierInfinity k) q ∘ h.isoPullback.hom) = _
    have hs : Function.Surjective (⇑h.isoPullback.hom) := h.isoPullback.hom.homeomorph.surjective
    rw [hs.range_comp, Scheme.Pullback.range_snd]
  have hi : Set.range (finiteFourierInfinity k).base =
      ((fourierProjectionCompactification k).i.opensRange : Set _)ᶜ := by
    rw [opensRange_fourierProjectionCompactification]
    exact ProjectiveLine.range_infinity _
  rw [hRange, hi, Set.preimage_compl, Scheme.Opens.range_ι]
  exact isCompl_compl.symm

instance quasiCompact_finiteFourierAffineSpecialOpen :
    QuasiCompact (finiteFourierAffineSpecialOpen k a).ι := by
  rw [finiteFourierAffineSpecialOpen, opensRange_fourierProjectionCompactification]
  let j := ProjectiveLine.affineChart (affineLine k)
  have hj : QuasiCompact j.opensRange.ι := by
    rw [← j.isoOpensRange_inv_comp]
    infer_instance
  exact MorphismProperty.of_isPullback (isPullback_morphismRestrict q j.opensRange) hj

/-- The structure map of a strict chart obtained from the identity is invertible. -/
theorem isIso_strictChartStructure_id {A : Type u} [CommRing A] (ι : A →+* endStrictRing κ) :
    IsIso (strictChartStructure ι (𝟙 (Spec (.of A)))) :=
  inferInstanceAs (IsIso (pullback.snd (𝟙 (Spec (.of A))) (Spec.map (CommRingCat.ofHom ι))))

/-- The geometric special point of the identity chart is the whole special fibre. -/
private theorem isIso_finiteFourierTargetPoint : IsIso (finiteFourierTargetPoint κ) := by
  let e := strictChartStructure (endStrictRingHom κ) (𝟙 (Spec (.of (endRing κ))))
  have : IsIso e := isIso_strictChartStructure_id _
  let r := pullback.snd e (strictTraitSpecialPoint κ)
  have : IsIso r := inferInstanceAs (IsIso (pullback.snd e (strictTraitSpecialPoint κ)))
  exact IsIso.of_isIso_fac_right (hh := IsIso.id _)
    (show finiteFourierTargetPoint κ ≫ r = 𝟙 _ from pullback.lift_snd _ _ _)

/-- For a complex supported at infinity, the projection counit is invertible on its stalk there. -/
theorem isIso_finiteFourierInfinityCounit
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {C : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (fourierChartSpecial p b)) Ab.{u + 1})
      (condensedRingObj Λ (fourierChartSpecial p b)))}
    (hC : IsZero (L(((finiteFourierAffineSpecialOpen k a).ι)^*⟦Λ⟧).obj C)) :
    IsIso (L((finiteFourierInfinityStrictPoint k a)^*⟦Λ⟧).map
      ((derivedUpperStarLowerStarAdjunction Λ (finiteFourierChartSpecialMap k a)).counit.app C)) := by
  have : IsIso (finiteFourierInfinityStrictPoint k a ≫ finiteFourierChartSpecialMap k a) := by
    rw [finiteFourierInfinityStrictPoint_comp]
    exact isIso_finiteFourierTargetPoint
  exact isIso_closedSupport_counit Λ (finiteFourierChartSpecialMap k a)
    (finiteFourierAffineSpecialOpen k a).ι (finiteFourierInfinityStrictPoint k a)
    (isCompl_finiteFourierInfinityStrictPoint_affineSpecialOpen k a) hC

private theorem isPullback_fibreMap {X₁ X₂ Y Z : Scheme.{u}}
    (u : X₁ ⟶ X₂) (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (g : Z ⟶ Y)
    (h : u ≫ f₂ = f₁) :
    IsPullback (pullback.fst f₁ g)
      (pullback.map f₁ g f₂ g u (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, h]) (by simp))
      u (pullback.fst f₂ g) := by
  subst f₁
  exact (IsPullback.of_right
    (by simpa only [pullback.lift_snd, Category.comp_id] using
      (IsPullback.of_hasPullback (u ≫ f₂) g).flip)
    (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f₂ g).flip).flip

section StrictChart

variable {A : Type u} [CommRing A] (ι : A →+* endStrictRing κ)
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (v : X₁ ⟶ X₂) (hv : v ≫ f₂ = f₁)

/-- The square on special fibres induced by a map of arithmetic charts is Cartesian. -/
theorem isPullback_traitNearbyModelMap_special :
    IsPullback (traitNearbyModel ι f₁).i (strictChartSpecialMap ι v hv)
      (strictChartMap ι v hv) (traitNearbyModel ι f₂).i :=
  isPullback_fibreMap _ _ _ _ (strictChartMap_structure ι v hv)

/-- The square on geometric generic fibres induced by a map of arithmetic charts is
Cartesian. -/
theorem isPullback_traitNearbyModelMap_geometricGeneric :
    IsPullback (traitNearbyModel ι f₁).ε (traitNearbyModelMap ι v hv).generic
      (strictChartMap ι v hv) (traitNearbyModel ι f₂).ε :=
  (isPullback_fibreMap _ _ _ _ (strictChartGenericMap_point ι v hv)).paste_horiz
    (isPullback_fibreMap _ _ _ _ (strictChartMap_structure ι v hv))

end StrictChart

local notation "π" => fourierTraitProjection p b
local notation "ε" => endStrictRingHom κ
local notation "e" => strictChartStructure ε (𝟙 (Spec (CommRingCat.of (endRing κ))))

instance isProper_finiteFourierChartMap : IsProper (finiteFourierChartMap k a) := by
  have hp : IsProper p := inferInstanceAs (IsProper (fourierProjectionCompactification k).g)
  have hπ : IsProper π := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p b) hp
  exact MorphismProperty.of_isPullback
    (isPullback_strictChartMap ε π (f₂ := 𝟙 _) (Category.comp_id _)).flip hπ

instance isProper_finiteFourierChartStructure : IsProper (strictChartStructure ε π) := by
  have : IsIso e := isIso_strictChartStructure_id ε
  have h := strictChartMap_structure ε π (f₂ := 𝟙 _) (Category.comp_id _)
  rw [← h]
  exact IsProper.comp (finiteFourierChartMap k a) e

end Langlands.Henniart.Laumon
