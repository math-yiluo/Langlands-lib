import Langlands.Correspondence.Laumon.LocalFourierBaseChange
import Langlands.Correspondence.Laumon.CondensedDerivedPullbackComparisons
import Langlands.Correspondence.Laumon.ArtinSchreierTraceBaseChange
import Langlands.Correspondence.Laumon.ConstantExtensionTrait

/-!
# Base change of the local Fourier kernels to the extended constants: coordinates

Ingredients for the base change of the local Fourier kernels along a finite extension
`k ⊂ k₁` inside the geometric constants:

* `kernelPullbackIso`: the pullback of a kernel construction `J ⋙ A ⋙ (- ⊗ K) ⋙ E` along a
  functor `P` is again a kernel construction, given a monoidal functor `F` exchanging `E` with
  `P` and identifications `A ⋙ F ≅ A₁`, `F K ≅ K₁`;
* `isPullback_fourierPlaneBaseChange`: the plane over `k₁` is the base change of the plane over
  `k` along `Spec k₁ → Spec k`;
* `exists_isLocalFourierChangedPlaneMap`: the coordinates of a phase over `k₁` exist;
* `isPullback_changedDomain`, `changedDomain_source`: the changed open of a phase is the
  pullback of its open along the changed chart, compatibly with the source coordinate.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option linter.unusedSectionVars false

namespace Langlands.Henniart.Laumon

section Pasting

variable {C₀ C₁ C₂ C₂' C₃ C₃' : Type*} [Category C₀] [Category C₁] [Category C₂]
  [Category C₂'] [Category C₃] [Category C₃'] [MonoidalCategory C₂] [MonoidalCategory C₂']

/-- The pullback along `P` of a kernel construction `J ⋙ A ⋙ (- ⊗ K) ⋙ E` is the kernel
construction `J ⋙ A₁ ⋙ (- ⊗ K₁) ⋙ E₁`, given a monoidal functor `F` with an exchange
`F ⋙ E₁ ≅ E ⋙ P`, an identification `A ⋙ F ≅ A₁` and an identification `F K ≅ K₁`. -/
def kernelPullbackIso (J : C₀ ⥤ C₁) (A : C₁ ⥤ C₂) (A₁ : C₁ ⥤ C₂') (E : C₂ ⥤ C₃)
    (E₁ : C₂' ⥤ C₃') (P : C₃ ⥤ C₃') (F : C₂ ⥤ C₂') [F.Monoidal] (K : C₂) (K₁ : C₂')
    (eE : F ⋙ E₁ ≅ E ⋙ P) (eA : A ⋙ F ≅ A₁) (eK : F.obj K ≅ K₁) :
    (J ⋙ A ⋙ tensorRight K ⋙ E) ⋙ P ≅ J ⋙ A₁ ⋙ tensorRight K₁ ⋙ E₁ :=
  Functor.isoWhiskerLeft (J ⋙ A ⋙ tensorRight K) eE.symm ≪≫
    Functor.isoWhiskerLeft (J ⋙ A)
      (Functor.isoWhiskerRight (Functor.Monoidal.commTensorRight F K).symm E₁) ≪≫
    Functor.isoWhiskerLeft (J ⋙ A ⋙ F)
      (Functor.isoWhiskerRight ((tensoringRight C₂').mapIso eK) E₁) ≪≫
    Functor.isoWhiskerLeft J (Functor.isoWhiskerRight eA (tensorRight K₁ ⋙ E₁))

end Pasting

section Coordinates

variable (k : Type u) [Field k]

/-- The structure map of the plane `A × A'` over `Spec k` is the second projection followed by
the structure map of the line. -/
theorem fourierPlane_hom_eq_snd :
    (fourierPlane k).hom = affinePlane.snd k ≫ (affineLine k ↘ Spec (.of k)) := by
  have hover : affinePlane.fst k ≫ (affineLine k ↘ Spec (.of k)) = (fourierPlane k).hom :=
    (inferInstance : (affinePlane.fst k).IsOver (Spec (.of k))).comp_over
  rw [← hover]
  exact pullback.condition

/-- The coordinates of a phase lie over `Spec k` through the chart `T ×_k T' → T'`. -/
theorem LocalFourierPhase.planeMap_over (φ : LocalFourierPhase) :
    φ.planeMap k ≫ (fourierPlane k).hom =
      φ.inclusion k ≫ localFourierChart k ≫ endTraitBase k := by
  refine (congrArg (φ.planeMap k ≫ ·) (fourierPlane_hom_eq_snd k)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  cases φ
  · have h₁ : LocalFourierPhase.planeMap k .zeroInfinity ≫ affinePlane.snd k =
        pullback.snd _ _ ≫ puncturedEndToLine k .dualInfinity :=
      pullback.lift_snd _ _ _
    refine (congrArg (· ≫ (affineLine k ↘ Spec (.of k))) h₁).trans ?_
    rw [Category.assoc, puncturedEndToLine_over, ← pullback.condition_assoc]
    rfl
  · have h₁ : LocalFourierPhase.planeMap k .infinityZero ≫ affinePlane.snd k =
        pullback.fst _ _ ≫ localFourierChart k ≫ endTraitToChart k .dualZero :=
      pullback.lift_snd _ _ _
    refine (congrArg (· ≫ (affineLine k ↘ Spec (.of k))) h₁).trans ?_
    rw [Category.assoc, Category.assoc, endTraitToChart_over]
    rfl
  · have h₁ : LocalFourierPhase.planeMap k .infinityInfinity ≫ affinePlane.snd k =
        pullback.fst _ _ ≫ pullback.snd _ _ ≫ puncturedEndToLine k .dualInfinity :=
      pullback.lift_snd _ _ _
    refine (congrArg (· ≫ (affineLine k ↘ Spec (.of k))) h₁).trans ?_
    rw [Category.assoc, Category.assoc, puncturedEndToLine_over, ← pullback.condition_assoc]
    exact (Category.assoc _ _ _).symm

end Coordinates

section PlaneBaseChange

open private isPullback_fourierPlaneBaseChange_snd
  from Langlands.Correspondence.Laumon.FourierFiniteBaseChange

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

/-- The plane over `k₁` is the base change of the plane over `k` along `Spec k₁ → Spec k`. -/
theorem isPullback_fourierPlaneBaseChange :
    IsPullback (fourierPlaneBaseChange k k₁) (fourierPlane k₁).hom (fourierPlane k).hom
      (Spec.map (CommRingCat.ofHom (algebraMap k k₁))) := by
  have h₂ : IsPullback (fourierLineBaseChange k k₁) (affineLine k₁ ↘ Spec (.of k₁))
      (affineLine k ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k k₁))) :=
    AffineSpace.isPullback_map _
  have h := (isPullback_fourierPlaneBaseChange_snd k k₁).paste_vert h₂
  rw [← fourierPlane_hom_eq_snd, ← fourierPlane_hom_eq_snd] at h
  exact h

end PlaneBaseChange

section ChangedCoordinates

variable {k : Type u} [Field k] (k₁ : Subfield (endGenericClosure k)) [Algebra k k₁]

/-- The constants of `k`, through the end ring and the constant extension trait, are the
constants of `k₁` through `k ⊂ k₁`, when `k ⊂ k₁` is compatible with the geometric constants. -/
theorem constantExtensionMap_comp_endConstantHom (hk₁ : k₁ ≤ endConstants k)
    (hc : ∀ c : k, ((algebraMap k k₁ c : k₁) : endGenericClosure k) = endConstantsHom k c) :
    (constantExtensionMap k₁).comp (endConstantHom k) =
      (constantExtensionConstantsHom k₁ hk₁).comp (algebraMap k k₁) :=
  RingHom.ext fun c => Subtype.ext (strictGenericHom_injective (hc c).symm)

/-- The base `Spec R₁ → Spec R → Spec k` of the changed chart factors through the extended
constants `Spec R₁ → Spec k₁ → Spec k`. -/
theorem constantExtensionMap_endTraitBase (hk₁ : k₁ ≤ endConstants k)
    (hc : ∀ c : k, ((algebraMap k k₁ c : k₁) : endGenericClosure k) = endConstantsHom k c) :
    Spec.map (CommRingCat.ofHom (constantExtensionMap k₁)) ≫ endTraitBase k =
      Spec.map (CommRingCat.ofHom (constantExtensionConstantsHom k₁ hk₁)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k₁)) := by
  have h := congrArg (fun g => Spec.map (CommRingCat.ofHom g))
    (constantExtensionMap_comp_endConstantHom k₁ hk₁ hc)
  simp only [CommRingCat.ofHom_comp, Spec.map_comp] at h
  exact h

/-- The coordinates `p₁` of a phase over the extended constants exist. -/
theorem exists_isLocalFourierChangedPlaneMap (hk₁ : k₁ ≤ endConstants k)
    (hc : ∀ c : k, ((algebraMap k k₁ c : k₁) : endGenericClosure k) = endConstantsHom k c)
    (φ : LocalFourierPhase) :
    ∃ p₁ : φ.changedDomain k k₁ ⟶ (fourierPlane k₁).left,
      IsLocalFourierChangedPlaneMap k k₁ hk₁ φ p₁ := by
  have h₁ : pullback.fst (φ.inclusion k)
      (chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k)) ≫
        φ.inclusion k =
      φ.changedInclusion k k₁ ≫
        chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k) :=
    pullback.condition
  have h₂ : chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k) ≫
      localFourierChart k =
      chartBaseChangeMap (constantExtensionMap k₁) (localFourierChart k) ≫
        Spec.map (CommRingCat.ofHom (constantExtensionMap k₁)) :=
    pullback.condition
  have w : (pullback.fst (φ.inclusion k)
      (chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k)) ≫
        φ.planeMap k) ≫ (fourierPlane k).hom =
      (φ.changedInclusion k k₁ ≫
        chartBaseChangeMap (constantExtensionMap k₁) (localFourierChart k) ≫
          Spec.map (CommRingCat.ofHom (constantExtensionConstantsHom k₁ hk₁))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k₁)) := by
    simp only [Category.assoc, LocalFourierPhase.planeMap_over k φ, reassoc_of% h₁,
      reassoc_of% h₂, constantExtensionMap_endTraitBase k₁ hk₁ hc]
  have hP := isPullback_fourierPlaneBaseChange k k₁
  exact ⟨hP.lift _ _ w, hP.lift_fst _ _ w, hP.lift_snd _ _ w⟩

end ChangedCoordinates

section ChangedDomain

variable {k : Type u} [Field k] (k₁ : Subfield (endGenericClosure k)) (φ : LocalFourierPhase)

/-- The open `U_φ ×_X X₁` of the changed chart is the pullback of `U_φ` along `X₁ → X`. -/
theorem isPullback_changedDomain :
    IsPullback (pullback.fst (φ.inclusion k)
        (chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k)))
      (φ.changedInclusion k k₁) (φ.inclusion k)
      (chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k)) :=
  IsPullback.of_hasPullback _ _

/-- The source coordinate of the changed open `U_φ ×_X X₁` through `U_φ` and through `X₁`. -/
theorem changedDomain_source :
    pullback.fst (φ.inclusion k)
        (chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k)) ≫
      (φ.inclusion k ≫ localFourierSource k) =
    φ.changedInclusion k k₁ ≫
      chartBaseChangeProjection (constantExtensionMap k₁) (localFourierChart k) ≫
        localFourierSource k :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ localFourierSource k) (isPullback_changedDomain k₁ φ).w).trans
      (Category.assoc _ _ _))

end ChangedDomain

end Langlands.Henniart.Laumon
