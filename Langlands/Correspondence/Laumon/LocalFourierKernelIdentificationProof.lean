import Langlands.Correspondence.Laumon.LocalFourierKernelIdentificationStatement
import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroGeometry
import Langlands.Correspondence.Laumon.InfiniteKernelFactorization
import Langlands.Correspondence.Laumon.CondensedDerivedPullbackComparisons

/-!
# The natural kernel identification of the local Fourier charts

This module proves `LocalFourierKernelIdentificationStatement`: for each local Fourier phase `φ`
it constructs a natural isomorphism `LocalFourierKernelIdentification ℓ ψ φ` between the pullback
along the map of charts `localFourierGlobalChartMap k φ` of the shifted global kernel `B̄_K[1]`
(resp. `B_K[1]` for `(∞,0')`) and the local kernel of the source restriction shifted by `[-1]`,
shifted by `[2]`. This is the identification of kernels in Laumon's Lemme (2.4.2.1), printed
p. 162.

## Geometry

* `isPullback_targetPuncturedLift`: a morphism `h : T ×_k T' → D × D'` over the trait at `∞'`
  restricts on `T × η'` to a morphism `targetPuncturedLift h hh : T × η' → D × A'`, and `T × η'` is
  the inverse image of `D × A'`.
* `planeMap_zeroInfinity_comp_jA`: for `(0,∞')` this morphism is the plane map
  `U_φ = T × η' → A × A'` followed by `A × A' ↪ D × A'`.
* `isPullback_planeMap_infinityInfinity`: for `(∞,∞')` the open `η × η'` is the inverse image of
  `A × A'` in `T × η'`. For `(∞,0')` the square is `isPullback_localFourierInfinityZeroPlaneMap`.

## Natural isomorphisms

* `derivedOpenExtensionRestrictionIso`: extension by zero followed by restriction to the open is
  the identity (the unit of `Dj_! ⊣ Lj^*` is invertible);
* `derivedOpenExtensionCompIso`: extensions by zero along two open immersions compose;
* extension by zero commutes with pullback along cartesian squares by
  `CondensedRing.derivedOpenExtensionPullbackIso`, and derived pullback is monoidal.

`localFourierKernelCoreIso` assembles the unshifted identification from an identification of the
pulled-back extension by zero (`localFourierZeroInfinityExtensionIso`,
`localFourierInfinityInfinityExtensionIso`, and the base change along the `(∞,0')` square) and of
the pulled-back source coordinate (`localFourierZeroInfinitySourceIso`,
`localFourierInfiniteSourceIso`: for an infinite source `U_φ` lies over `η`).
`localFourierKernelShiftIso` adds the shifts: pullback commutes with `[1]`, the local kernel
functor commutes with the shifts, and `[-1] ⋙ T ⋙ [2] ≅ T ⋙ [1]`.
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

section Geometry

variable (k : Type u) [Field k]

set_option quotPrecheck false

local notation "jA" => (fourierProjectionCompactification k).i
local notation "jC" => (fourierCompletionChart k).left
local notation "mD" => ProjectiveSpace.map (ULift (Fin 2)) (fourierDualCompletion k).hom
local notation "mA" => ProjectiveSpace.map (ULift (Fin 2)) (fourierLine k).hom
local notation "aC" => ProjectiveLine.affineChart (Spec (.of k))
local notation "w₀" => pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity)
local notation "r'" => pullback.snd (localFourierChart k) (puncturedEndToTrait k .dualInfinity)
local notation "PD" => (Scheme.overProjectiveLine (fourierDualCompletion k)).left
local notation "PA" => (Scheme.overProjectiveLine (fourierLine k)).left

/-- The open immersions `A × A' ↪ D × A' ↪ D × D'` followed by the projection to `D'`. -/
theorem fourierPlaneCompletion_proj :
    jA ≫ jC ≫ infiniteFourierProjection k = affinePlane.snd k ≫ aC := by
  have h₁ : jC ≫ infiniteFourierProjection k =
      (Scheme.overProjectiveLineProj (fourierLine k)).left ≫ (fourierDualChart k).left :=
    (Scheme.isPullback_overProjectiveLineMap (fourierDualChart k)).w
  have h₂ : jA ≫ (Scheme.overProjectiveLineProj (fourierLine k)).left = affinePlane.snd k :=
    (fourierProjectionCompactification k).comm.symm
  exact (congrArg (jA ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (fourierDualChart k).left) h₂))

/-- The open immersion `D × A' ↪ D × D'` followed by the projection to `D`. -/
theorem fourierCompletionChart_map : jC ≫ mD = mA := by
  change ProjectiveSpace.map _ (fourierDualChart k).left ≫ mD = mA
  rw [← ProjectiveSpace.map_comp, Over.w (fourierDualChart k)]

variable {k}

/-- The morphism `T × η' → D × A'` determined by a morphism `h : T ×_k T' → D × D'` lying over
the trait at `∞'`: its components are the restriction of `h` and the coordinate `1/t'`. -/
def targetPuncturedLift (h : localFourierProduct k ⟶ PD)
    (hh : h ≫ infiniteFourierProjection k = localFourierChart k ≫ infiniteFourierTargetTrait k) :
    localFourierTargetPunctured k ⟶ PA :=
  (Scheme.isPullback_overProjectiveLineMap (fourierDualChart k)).lift (w₀ ≫ h)
    (r' ≫ puncturedEndToLine k .dualInfinity) (by
      rw [Category.assoc, hh, ← Category.assoc, pullback.condition, Category.assoc]
      exact (congrArg (r' ≫ ·) (isPullback_puncturedEndToLine_infinity k).w.symm).trans
        (Category.assoc _ _ _).symm)

/-- The lift followed by `D × A' ↪ D × D'` is the restriction of `h` to `T × η'`. -/
theorem targetPuncturedLift_jC (h : localFourierProduct k ⟶ PD)
    (hh : h ≫ infiniteFourierProjection k = localFourierChart k ≫ infiniteFourierTargetTrait k) :
    targetPuncturedLift h hh ≫ jC = w₀ ≫ h :=
  IsPullback.lift_fst _ _ _ _

/-- The second coordinate of the lift is the coordinate `1/t'` of `η'`. -/
theorem targetPuncturedLift_proj (h : localFourierProduct k ⟶ PD)
    (hh : h ≫ infiniteFourierProjection k = localFourierChart k ≫ infiniteFourierTargetTrait k) :
    targetPuncturedLift h hh ≫ (Scheme.overProjectiveLineProj (fourierLine k)).left =
      r' ≫ puncturedEndToLine k .dualInfinity :=
  IsPullback.lift_snd _ _ _ _

/-- The inverse image of `D × A'` under a morphism `h : T ×_k T' → D × D'` over the trait at `∞'`
is `T × η'`. -/
theorem isPullback_targetPuncturedLift (h : localFourierProduct k ⟶ PD)
    (hh : h ≫ infiniteFourierProjection k = localFourierChart k ≫ infiniteFourierTargetTrait k) :
    IsPullback (targetPuncturedLift h hh) w₀ jC h := by
  refine IsPullback.of_right ?_ (targetPuncturedLift_jC h hh)
    (Scheme.isPullback_overProjectiveLineMap (fourierDualChart k)).flip
  rw [targetPuncturedLift_proj, hh]
  exact (IsPullback.of_hasPullback _ _).flip.paste_horiz
    (isPullback_puncturedEndToLine_infinity k)

/-- A morphism to `A × A'` whose coordinates are compatible with `h` gives, followed by
`A × A' ↪ D × A'`, the morphism `targetPuncturedLift h hh` precomposed with `c`. -/
theorem comp_jA_eq_targetPuncturedLift (h : localFourierProduct k ⟶ PD)
    (hh : h ≫ infiniteFourierProjection k = localFourierChart k ≫ infiniteFourierTargetTrait k)
    (e : FourierEnd) (hm : h ≫ mD = localFourierSource k ≫ endTraitToProjectiveLine k e)
    {V : Scheme.{u}} (c : V ⟶ localFourierTargetPunctured k) (x : V ⟶ affinePlane k)
    (hx₁ : x ≫ affinePlane.fst k ≫ aC =
      c ≫ w₀ ≫ localFourierSource k ≫ endTraitToProjectiveLine k e)
    (hx₂ : x ≫ affinePlane.snd k = c ≫ r' ≫ puncturedEndToLine k .dualInfinity) :
    x ≫ jA = c ≫ targetPuncturedLift h hh := by
  have hj : jA ≫ (Scheme.overProjectiveLineProj (fourierLine k)).left = affinePlane.snd k :=
    (fourierProjectionCompactification k).comm.symm
  have hw := (isPullback_puncturedEndToLine_infinity k).w
  have hc : w₀ ≫ localFourierChart k = r' ≫ puncturedEndToTrait k .dualInfinity :=
    pullback.condition
  have key : x ≫ jA ≫ jC = c ≫ w₀ ≫ h := by
    apply (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2))
      (fourierDualCompletion k).hom).hom_ext
    · calc (x ≫ jA ≫ jC) ≫ mD = x ≫ (jA ≫ jC) ≫ mD := Category.assoc _ _ _
        _ = x ≫ jA ≫ jC ≫ mD := congrArg (x ≫ ·) (Category.assoc _ _ _)
        _ = x ≫ affinePlane.fst k ≫ aC := congrArg (x ≫ ·) (fourierKernelCharts_comp_sourceProjection k)
        _ = c ≫ w₀ ≫ localFourierSource k ≫ endTraitToProjectiveLine k e := hx₁
        _ = c ≫ w₀ ≫ h ≫ mD := congrArg (fun y ↦ c ≫ w₀ ≫ y) hm.symm
        _ = c ≫ (w₀ ≫ h) ≫ mD := congrArg (c ≫ ·) (Category.assoc _ _ _).symm
        _ = (c ≫ w₀ ≫ h) ≫ mD := (Category.assoc _ _ _).symm
    · calc (x ≫ jA ≫ jC) ≫ infiniteFourierProjection k =
            x ≫ (jA ≫ jC) ≫ infiniteFourierProjection k := Category.assoc _ _ _
        _ = x ≫ jA ≫ jC ≫ infiniteFourierProjection k :=
            congrArg (x ≫ ·) (Category.assoc _ _ _)
        _ = (x ≫ affinePlane.snd k ≫ aC : V ⟶ (fourierDualCompletion k).left) :=
            congrArg (x ≫ ·) (fourierPlaneCompletion_proj k)
        _ = ((x ≫ affinePlane.snd k) ≫ aC : V ⟶ (fourierDualCompletion k).left) :=
            (Category.assoc _ _ _).symm
        _ = ((c ≫ r' ≫ puncturedEndToLine k .dualInfinity) ≫ aC :
              V ⟶ (fourierDualCompletion k).left) := congrArg (· ≫ aC) hx₂
        _ = (c ≫ (r' ≫ puncturedEndToLine k .dualInfinity) ≫ aC :
              V ⟶ (fourierDualCompletion k).left) := Category.assoc _ _ _
        _ = (c ≫ r' ≫ puncturedEndToLine k .dualInfinity ≫ aC :
              V ⟶ (fourierDualCompletion k).left) :=
            congrArg (c ≫ ·) (Category.assoc _ _ _)
        _ = c ≫ r' ≫ puncturedEndToTrait k .dualInfinity ≫ infiniteFourierTargetTrait k :=
            congrArg (fun y ↦ c ≫ r' ≫ y) hw
        _ = c ≫ (r' ≫ puncturedEndToTrait k .dualInfinity) ≫ infiniteFourierTargetTrait k :=
            congrArg (c ≫ ·) (Category.assoc _ _ _).symm
        _ = c ≫ (w₀ ≫ localFourierChart k) ≫ infiniteFourierTargetTrait k :=
            congrArg (fun y ↦ c ≫ y ≫ infiniteFourierTargetTrait k) hc.symm
        _ = c ≫ w₀ ≫ localFourierChart k ≫ infiniteFourierTargetTrait k :=
            congrArg (c ≫ ·) (Category.assoc _ _ _)
        _ = c ≫ w₀ ≫ h ≫ infiniteFourierProjection k := congrArg (fun y ↦ c ≫ w₀ ≫ y) hh.symm
        _ = c ≫ (w₀ ≫ h) ≫ infiniteFourierProjection k :=
            congrArg (c ≫ ·) (Category.assoc _ _ _).symm
        _ = (c ≫ w₀ ≫ h) ≫ infiniteFourierProjection k := (Category.assoc _ _ _).symm
  apply (Scheme.isPullback_overProjectiveLineMap (fourierDualChart k)).hom_ext
  · exact (Category.assoc _ _ _).trans (key.trans ((congrArg (c ≫ ·)
      (targetPuncturedLift_jC h hh)).symm.trans (Category.assoc _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) hj).trans (hx₂.trans ((congrArg (c ≫ ·)
      (targetPuncturedLift_proj h hh)).symm.trans (Category.assoc _ _ _).symm)))

variable (k)

/-- The morphism `T ×_k T' → D × D'` of the phase `(0,∞')`. -/
abbrev zeroInfinityGlobalMap : localFourierProduct k ⟶ PD :=
  localFourierGlobalChartMap k .zeroInfinity ≫
    pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k)

/-- The morphism `T ×_k T' → D × D'` of the phase `(∞,∞')`. -/
abbrev infinityInfinityGlobalMap : localFourierProduct k ⟶ PD :=
  localFourierGlobalChartMap k .infinityInfinity ≫
    pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k)

/-- The map of charts of `(0,∞')` lies over the trait at `∞'`. -/
theorem zeroInfinityGlobalMap_target :
    zeroInfinityGlobalMap k ≫ infiniteFourierProjection k =
      localFourierChart k ≫ infiniteFourierTargetTrait k :=
  (Category.assoc _ _ _).trans (localFourierGlobalChartMap_target k .zeroInfinity)

/-- The map of charts of `(∞,∞')` lies over the trait at `∞'`. -/
theorem infinityInfinityGlobalMap_target :
    infinityInfinityGlobalMap k ≫ infiniteFourierProjection k =
      localFourierChart k ≫ infiniteFourierTargetTrait k :=
  (Category.assoc _ _ _).trans (localFourierGlobalChartMap_target k .infinityInfinity)

/-- The map of charts of `(0,∞')` lies over the trait at `0` of the source. -/
theorem zeroInfinityGlobalMap_projective :
    zeroInfinityGlobalMap k ≫ mD = localFourierSource k ≫ endTraitToProjectiveLine k .zero :=
  (Category.assoc _ _ _).trans (localFourierGlobalChartMap_projective k .zeroInfinity)

/-- The map of charts of `(∞,∞')` lies over the trait at `∞` of the source. -/
theorem infinityInfinityGlobalMap_projective :
    infinityInfinityGlobalMap k ≫ mD =
      localFourierSource k ≫ endTraitToProjectiveLine k .infinity :=
  (Category.assoc _ _ _).trans (localFourierGlobalChartMap_projective k .infinityInfinity)

/-- On the `(0,∞')` chart the morphism `T × η' → D × A'` is the plane map followed by
`A × A' ↪ D × A'`. -/
theorem planeMap_zeroInfinity_comp_jA :
    LocalFourierPhase.planeMap k .zeroInfinity ≫ jA =
      targetPuncturedLift (zeroInfinityGlobalMap k) (zeroInfinityGlobalMap_target k) := by
  refine (comp_jA_eq_targetPuncturedLift _ _ .zero (zeroInfinityGlobalMap_projective k) (𝟙 _) _
    ?_ ?_).trans (Category.id_comp _)
  · have h₁ : LocalFourierPhase.planeMap k .zeroInfinity ≫ affinePlane.fst k =
        w₀ ≫ localFourierSource k ≫ endTraitToChart k .zero := pullback.lift_fst _ _ _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ aC) h₁).trans ?_)
    refine ((Category.assoc _ _ _).trans ((congrArg (w₀ ≫ ·) (Category.assoc _ _ _)).trans
      ?_)).trans (Category.id_comp _).symm
    rfl
  · rw [Category.id_comp]
    exact pullback.lift_snd _ _ _

local notation "aII" => pullback.fst (w₀ ≫ localFourierSource k) (puncturedEndToTrait k .infinity)
local notation "rII" => pullback.snd (w₀ ≫ localFourierSource k) (puncturedEndToTrait k .infinity)

/-- On the `(∞,∞')` chart the open `η × η'` is the inverse image of `A × A'` in `T × η'`. -/
theorem isPullback_planeMap_infinityInfinity :
    IsPullback (LocalFourierPhase.planeMap k .infinityInfinity) aII jA
      (targetPuncturedLift (infinityInfinityGlobalMap k) (infinityInfinityGlobalMap_target k)) := by
  have hq : LocalFourierPhase.planeMap k .infinityInfinity ≫ affinePlane.fst k =
      rII ≫ puncturedEndToLine k .infinity := pullback.lift_fst _ _ _
  have hq₂ : LocalFourierPhase.planeMap k .infinityInfinity ≫ affinePlane.snd k =
      aII ≫ r' ≫ puncturedEndToLine k .dualInfinity := pullback.lift_snd _ _ _
  have hp : aII ≫ w₀ ≫ localFourierSource k = rII ≫ puncturedEndToTrait k .infinity :=
    pullback.condition
  have hw := (isPullback_puncturedEndToLine_infinity k).w
  have e₂ : targetPuncturedLift (infinityInfinityGlobalMap k) (infinityInfinityGlobalMap_target k) ≫
      mA = (w₀ ≫ localFourierSource k) ≫ endTraitToProjectiveLine k .infinity :=
    calc targetPuncturedLift (infinityInfinityGlobalMap k) (infinityInfinityGlobalMap_target k) ≫ mA
        = targetPuncturedLift (infinityInfinityGlobalMap k)
            (infinityInfinityGlobalMap_target k) ≫ jC ≫ mD :=
          congrArg (_ ≫ ·) (fourierCompletionChart_map k).symm
      _ = (targetPuncturedLift (infinityInfinityGlobalMap k)
            (infinityInfinityGlobalMap_target k) ≫ jC) ≫ mD := (Category.assoc _ _ _).symm
      _ = (w₀ ≫ infinityInfinityGlobalMap k) ≫ mD :=
          congrArg (· ≫ mD) (targetPuncturedLift_jC _ _)
      _ = w₀ ≫ infinityInfinityGlobalMap k ≫ mD := Category.assoc _ _ _
      _ = w₀ ≫ localFourierSource k ≫ endTraitToProjectiveLine k .infinity :=
          congrArg (w₀ ≫ ·) (infinityInfinityGlobalMap_projective k)
      _ = (w₀ ≫ localFourierSource k) ≫ endTraitToProjectiveLine k .infinity :=
          (Category.assoc _ _ _).symm
  have s₀ : IsPullback (rII ≫ puncturedEndToLine k .infinity) aII aC
      ((w₀ ≫ localFourierSource k) ≫ endTraitToProjectiveLine k .infinity) :=
    (IsPullback.of_hasPullback _ _).flip.paste_horiz (isPullback_puncturedEndToLine_infinity k)
  have hx₁ : LocalFourierPhase.planeMap k .infinityInfinity ≫ affinePlane.fst k ≫ aC =
      aII ≫ w₀ ≫ localFourierSource k ≫ endTraitToProjectiveLine k .infinity :=
    calc LocalFourierPhase.planeMap k .infinityInfinity ≫ affinePlane.fst k ≫ aC
        = (LocalFourierPhase.planeMap k .infinityInfinity ≫ affinePlane.fst k) ≫ aC :=
          (Category.assoc _ _ _).symm
      _ = (rII ≫ puncturedEndToLine k .infinity) ≫ aC := congrArg (· ≫ aC) hq
      _ = rII ≫ puncturedEndToLine k .infinity ≫ aC := Category.assoc _ _ _
      _ = rII ≫ puncturedEndToTrait k .infinity ≫ endTraitToProjectiveLine k .infinity :=
          congrArg (rII ≫ ·) hw
      _ = (rII ≫ puncturedEndToTrait k .infinity) ≫ endTraitToProjectiveLine k .infinity :=
          (Category.assoc _ _ _).symm
      _ = (aII ≫ w₀ ≫ localFourierSource k) ≫ endTraitToProjectiveLine k .infinity :=
          congrArg (· ≫ endTraitToProjectiveLine k .infinity) hp.symm
      _ = aII ≫ (w₀ ≫ localFourierSource k) ≫ endTraitToProjectiveLine k .infinity :=
          Category.assoc _ _ _
      _ = aII ≫ w₀ ≫ localFourierSource k ≫ endTraitToProjectiveLine k .infinity :=
          congrArg (aII ≫ ·) (Category.assoc _ _ _)
  refine IsPullback.of_right ?_ (comp_jA_eq_targetPuncturedLift _ _ .infinity
      (infinityInfinityGlobalMap_projective k) _ _ hx₁ hq₂)
    (isPullback_fourierProjectionCompactification_source k)
  exact (congrArg₂ (fun a b ↦ IsPullback a aII aC b) hq e₂).mpr s₀

end Geometry

section Generic

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The restriction of an extension by zero to the open: `D(j)_! ⋙ L(t)^* ≅ L(s)^*` for
`t = s ≫ j`, from the invertible unit of `Dj_! ⊣ Lj^*`. -/
def derivedOpenExtensionRestrictionIso {V U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (s : V ⟶ U) {t : V ⟶ X} (h : s ≫ j = t) :
    D((j)_!open⟦Λ⟧) ⋙ L((t)^*⟦Λ⟧) ≅ L((s)^*⟦Λ⟧) :=
  Functor.isoWhiskerLeft _ (leftDerivedUpperStarCompOfEq Λ h) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (asIso (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j).unit).symm _ ≪≫
    Functor.leftUnitor _

/-- The extensions by zero along two open immersions compose: the conjugate of the composition
isomorphism of the derived pullbacks. -/
def derivedOpenExtensionCompIso {W U X : Scheme.{u}} (a : W ⟶ U) (b : U ⟶ X) [IsOpenImmersion a]
    [IsOpenImmersion b] :
    D((a)_!open⟦Λ⟧) ⋙ D((b)_!open⟦Λ⟧) ≅ D((a ≫ b)_!open⟦Λ⟧) :=
  (conjugateIsoEquiv (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ (a ≫ b))
    ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ a).comp
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ b))).symm
    (leftDerivedUpperStarComp Λ a b)

/-- Pullback, tensor product with a fixed complex and extension by zero commute with the
shifts. -/
@[instance_reducible]
def pullbackTensorExtensionCommShift {U X Y : Scheme.{u}} (a : U ⟶ X) (j : U ⟶ Y)
    [IsOpenImmersion j]
    (W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab)
      (condensedRingObj Λ U))) :
    (L((a)^*⟦Λ⟧) ⋙ tensorRight W ⋙ D((j)_!open⟦Λ⟧)).CommShift ℤ :=
  letI : (tensorRight W).CommShift ℤ := DerivedCategory.commShiftTensorRight _ W
  inferInstance

end Generic

/-- For a functor `T` commuting with the shifts, `[-1] ⋙ T ⋙ [2] ≅ T ⋙ [1]`. -/
def shiftNegOneTwoIso {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]
    (T : C ⥤ D) [T.CommShift ℤ] :
    shiftFunctor C (-1 : ℤ) ⋙ T ⋙ shiftFunctor D (2 : ℤ) ≅ T ⋙ shiftFunctor D (1 : ℤ) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (T.commShiftIso (-1 : ℤ)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft T (shiftFunctorAdd' D (-1 : ℤ) 2 1 (by norm_num)).symm

section Identification

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "A₀" => affineLine k

/-- The pulled-back unshifted global kernel is the local kernel of the source restriction, given
an identification `eE` of the pulled-back extension by zero and an identification `eR` of the
pulled-back source coordinate. -/
def localFourierKernelCoreIso (φ : LocalFourierPhase) {Y : Scheme.{u}}
    (E : DΛ[(fourierPlane k).left] ⥤ DΛ[Y]) (h : localFourierProduct k ⟶ Y)
    (eE : E ⋙ L((h)^*⟦Λ⟧) ≅ L((φ.planeMap k)^*⟦Λ⟧) ⋙ D((φ.inclusion k)_!open⟦Λ⟧))
    (R : DΛ[A₀] ⥤ DΛ[endTrait k .zero])
    (eR : L((φ.planeMap k ≫ (fourierFirstProjection k).left)^*⟦Λ⟧) ≅
      R ⋙ L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧)) :
    L(((fourierFirstProjection k).left)^*⟦Λ⟧) ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ).obj ⋙ E ⋙ L((h)^*⟦Λ⟧) ≅
      R ⋙ localFourierTraitKernel ℓ ψ φ :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ eE) ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.Monoidal.commTensorRight L((φ.planeMap k)^*⟦Λ⟧) _).symm _ ≪≫
      Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((leftDerivedUpperStarComp Λ (φ.planeMap k) (fourierFirstProjection k).left).symm ≪≫ eR) _ ≪≫
    Functor.associator _ _ _

/-- The shifts: from an identification of the unshifted kernels, the identification of
`B ⋙ [1] ⋙ L(p)^* ⋙ L(g)^*` with `R ⋙ [-1] ⋙ T ⋙ [2]`. -/
def localFourierKernelShiftIso (φ : LocalFourierPhase) {Y P : Scheme.{u}}
    (B : Dᵇc(A₀)⟦Λ⟧ ⥤ DΛ[Y]) (p : P ⟶ Y) (g : localFourierProduct k ⟶ P)
    (R : Dᵇc(A₀)⟦Λ⟧ ⥤ DΛ[endTrait k .zero])
    (core : B ⋙ L((g ≫ p)^*⟦Λ⟧) ≅ R ⋙ localFourierTraitKernel ℓ ψ φ) :
    (B ⋙ shiftFunctor _ (1 : ℤ) ⋙ L((p)^*⟦Λ⟧)) ⋙ L((g)^*⟦Λ⟧) ≅
      R ⋙ shiftFunctor _ (-1 : ℤ) ⋙ localFourierTraitKernel ℓ ψ φ ⋙ shiftFunctor _ (2 : ℤ) :=
  letI : (localFourierTraitKernel ℓ ψ φ).CommShift ℤ :=
    pullbackTensorExtensionCommShift Λ (φ.inclusion k ≫ localFourierSource k) (φ.inclusion k)
      (L((φ.planeMap k)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj)
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft B (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (leftDerivedUpperStarComp Λ g p).symm ≪≫
      L((g ≫ p)^*⟦Λ⟧).commShiftIso (1 : ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight core _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft R (shiftNegOneTwoIso (localFourierTraitKernel ℓ ψ φ)).symm

set_option quotPrecheck false
local notation "jA" => (fourierProjectionCompactification k).i
local notation "jC" => (fourierCompletionChart k).left
local notation "w₀" => pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity)
local notation "ι" => (boundedConstructible _).ι
/- The extensions by zero along `A × A' ↪ D × A'` and `D × A' ↪ D × D'`, elaborated at the
native types of the open immersions so that their instances are found. -/
local notation "EA" => (D((jA)_!open⟦Λ⟧) : _ ⥤ _)
local notation "EC" => (D((jC)_!open⟦Λ⟧) : _ ⥤ _)

/-- The open immersion `D × A' ↪ D × D'`, as a morphism between the projective lines over `A'`
and over `D'`. -/
local instance isOpenImmersion_fourierCompletionChart' :
    @IsOpenImmersion (Scheme.overProjectiveLine (fourierLine k)).left
      (Scheme.overProjectiveLine (fourierDualCompletion k)).left (fourierCompletionChart k).left :=
  inferInstanceAs (IsOpenImmersion (fourierCompletionChart k).left)

/-- The kernel `B_K` extended by zero to `D × A'`, followed by the inclusion of bounded
constructible complexes, is the composite of the ambient pullback, tensor product with the
Artin–Schreier kernel and extension by zero. -/
def fourierKernelZeroExtensionCompatibility :
    fourierKernelZeroExtension k ℓ ψ ⋙ ι ≅
      ι ⋙ L(((fourierFirstProjection k).left)^*⟦Λ⟧) ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ).obj ⋙ EA :=
  Functor.isoWhiskerLeft
      (boundedConstructibleUpperStar Λ ℓ (fourierFirstProjection k) ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ))
      (boundedConstructibleOpenImmersionLowerShriekCompatibility Λ ℓ
        ((fourierProjectionCompactification k).overI (f := fourierSecondProjection k))) ≪≫
    Functor.isoWhiskerLeft (boundedConstructibleUpperStar Λ ℓ (fourierFirstProjection k))
      (Functor.isoWhiskerRight
        (Functor.Monoidal.commTensorRight ι (arithmeticFourierKernel k ℓ ψ)).symm
        EA) ≪≫
    Functor.isoWhiskerRight
      (boundedConstructibleUpperStarCompatibility Λ ℓ (fourierFirstProjection k))
      (tensorRight (arithmeticFourierKernel k ℓ ψ).obj ⋙ EA)

/-- The kernel `B̄_K` on `D × D'`, followed by the inclusion of bounded constructible complexes,
is the composite of the ambient pullback, tensor product with the Artin–Schreier kernel and the
two extensions by zero. -/
def extendedFourierKernelCompatibility :
    extendedFourierKernel k ℓ ψ ⋙ ι ≅
      ι ⋙ L(((fourierFirstProjection k).left)^*⟦Λ⟧) ⋙
        tensorRight (arithmeticFourierKernel k ℓ ψ).obj ⋙
        (EA ⋙ EC) :=
  Functor.isoWhiskerLeft (fourierKernelZeroExtension k ℓ ψ)
      (boundedConstructibleOpenImmersionLowerShriekCompatibility Λ ℓ (fourierCompletionChart k)) ≪≫
    Functor.isoWhiskerRight (fourierKernelZeroExtensionCompatibility ℓ ψ) EC

/-- On the chart `(0,∞')`: the pullback to `T ×_k T'` of the extension by zero along
`A × A' ↪ D × A' ↪ D × D'` is the extension by zero along `T × η' ↪ T ×_k T'` of the pullback
along the plane map. -/
def localFourierZeroInfinityExtensionIso :
    (EA ⋙ EC) ⋙ L((zeroInfinityGlobalMap k)^*⟦Λ⟧) ≅
      L((LocalFourierPhase.planeMap k .zeroInfinity)^*⟦Λ⟧) ⋙
        D((LocalFourierPhase.inclusion k .zeroInfinity)_!open⟦Λ⟧) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (CondensedRing.derivedOpenExtensionPullbackIso Λ
      (isPullback_targetPuncturedLift _ (zeroInfinityGlobalMap_target k))).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedOpenExtensionRestrictionIso Λ jA
      (LocalFourierPhase.planeMap k .zeroInfinity) (planeMap_zeroInfinity_comp_jA k)) _

/-- On the chart `(∞,∞')`: the pullback to `T ×_k T'` of the extension by zero along
`A × A' ↪ D × A' ↪ D × D'` is the extension by zero along `η × η' ↪ T ×_k T'` of the pullback
along the plane map. -/
def localFourierInfinityInfinityExtensionIso :
    (EA ⋙ EC) ⋙ L((infinityInfinityGlobalMap k)^*⟦Λ⟧) ≅
      L((LocalFourierPhase.planeMap k .infinityInfinity)^*⟦Λ⟧) ⋙
        D((LocalFourierPhase.inclusion k .infinityInfinity)_!open⟦Λ⟧) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (CondensedRing.derivedOpenExtensionPullbackIso Λ
      (isPullback_targetPuncturedLift _ (infinityInfinityGlobalMap_target k))).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (CondensedRing.derivedOpenExtensionPullbackIso Λ
      (isPullback_planeMap_infinityInfinity k)).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedOpenExtensionCompIso Λ
      (pullback.fst (w₀ ≫ localFourierSource k) (puncturedEndToTrait k .infinity)) w₀)

omit [Fintype k] in
/-- On the chart `(0,∞')` the source coordinate of the plane map is the chart `T → A` of the
source trait. -/
theorem zeroInfinity_planeMap_fst :
    (LocalFourierPhase.inclusion k .zeroInfinity ≫ localFourierSource k) ≫
        endTraitToChart k .zero =
      LocalFourierPhase.planeMap k .zeroInfinity ≫ (fourierFirstProjection k).left :=
  (Category.assoc _ _ _).trans (pullback.lift_fst _ _ _).symm

/-- On the chart `(0,∞')`, the source coordinate of the plane map factors through the chart
`T → A` of the source trait. -/
def localFourierZeroInfinitySourceIso :
    L((LocalFourierPhase.planeMap k .zeroInfinity ≫ (fourierFirstProjection k).left)^*⟦Λ⟧) ≅
      L((endTraitToChart k .zero)^*⟦Λ⟧) ⋙
        L((LocalFourierPhase.inclusion k .zeroInfinity ≫ localFourierSource k)^*⟦Λ⟧) :=
  leftDerivedUpperStarCompOfEq Λ (zeroInfinity_planeMap_fst (k := k))

/-- For an infinite source, the source coordinate of the plane map factors through the punctured
source trait `r : U_φ → η`; the pullback along it is the restriction of the extension by zero
`η ↪ T`. -/
def localFourierInfiniteSourceIso (φ : LocalFourierPhase)
    (r : φ.domain k ⟶ puncturedEnd k .infinity)
    (hr : r ≫ puncturedEndToTrait k .zero = φ.inclusion k ≫ localFourierSource k)
    (hq : r ≫ puncturedEndToLine k .infinity =
      φ.planeMap k ≫ (fourierFirstProjection k).left) :
    L((φ.planeMap k ≫ (fourierFirstProjection k).left)^*⟦Λ⟧) ≅
      (L((puncturedEndToLine k .infinity)^*⟦Λ⟧) ⋙ D((puncturedEndToTrait k .zero)_!open⟦Λ⟧)) ⋙
        L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧) :=
  leftDerivedUpperStarCompOfEq Λ hq ≪≫
    Functor.isoWhiskerLeft _ (derivedOpenExtensionRestrictionIso Λ _ r hr).symm ≪≫
    (Functor.associator _ _ _).symm

/-- The natural kernel identification on the chart `(0,∞')`. -/
def localFourierZeroInfinityKernelIdentification :
    LocalFourierKernelIdentification ℓ ψ .zeroInfinity :=
  localFourierKernelShiftIso ℓ ψ .zeroInfinity (extendedFourierKernel k ℓ ψ ⋙ ι)
    (pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (localFourierGlobalChartMap k .zeroInfinity) (localFourierSourceRestriction ℓ .zeroInfinity)
    (Functor.isoWhiskerRight (extendedFourierKernelCompatibility ℓ ψ) _ ≪≫
      Functor.isoWhiskerLeft ι
        (localFourierKernelCoreIso ℓ ψ .zeroInfinity _ (zeroInfinityGlobalMap k)
          (localFourierZeroInfinityExtensionIso ℓ)
          _ (localFourierZeroInfinitySourceIso ℓ)))

/-- The natural kernel identification on the chart `(∞,0')`. -/
def localFourierInfinityZeroKernelIdentification :
    LocalFourierKernelIdentification ℓ ψ .infinityZero :=
  localFourierKernelShiftIso ℓ ψ .infinityZero (fourierKernelZeroExtension k ℓ ψ ⋙ ι)
    (pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k k 0))
    (localFourierGlobalChartMap k .infinityZero) (localFourierSourceRestriction ℓ .infinityZero)
    (Functor.isoWhiskerRight (fourierKernelZeroExtensionCompatibility ℓ ψ) _ ≪≫
      Functor.isoWhiskerLeft ι
        (localFourierKernelCoreIso ℓ ψ .infinityZero _
          (localFourierGlobalChartMap k .infinityZero ≫
            pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k k 0))
          (CondensedRing.derivedOpenExtensionPullbackIso Λ
            (isPullback_localFourierInfinityZeroPlaneMap k)).symm _
          (localFourierInfiniteSourceIso ℓ .infinityZero
            (pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity))
            pullback.condition.symm (localFourierInfinityZeroPlaneMap_fst k).symm)))

/-- The natural kernel identification on the chart `(∞,∞')`. -/
def localFourierInfinityInfinityKernelIdentification :
    LocalFourierKernelIdentification ℓ ψ .infinityInfinity :=
  localFourierKernelShiftIso ℓ ψ .infinityInfinity (extendedFourierKernel k ℓ ψ ⋙ ι)
    (pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (localFourierGlobalChartMap k .infinityInfinity)
    (localFourierSourceRestriction ℓ .infinityInfinity)
    (Functor.isoWhiskerRight (extendedFourierKernelCompatibility ℓ ψ) _ ≪≫
      Functor.isoWhiskerLeft ι
        (localFourierKernelCoreIso ℓ ψ .infinityInfinity _ (infinityInfinityGlobalMap k)
          (localFourierInfinityInfinityExtensionIso ℓ) _
          (localFourierInfiniteSourceIso ℓ .infinityInfinity
            (pullback.snd (w₀ ≫ localFourierSource k) (puncturedEndToTrait k .infinity))
            (pullback.condition.symm.trans (Category.assoc _ _ _).symm)
            (pullback.lift_fst _ _ _).symm)))

end Identification

/-- **The natural kernel identification of the local Fourier charts** (Laumon 1987,
Lemme (2.4.2.1), printed p. 162). -/
theorem localFourierKernelIdentification : LocalFourierKernelIdentificationStatement.{u} := by
  intro k _ _ ℓ _ _ ψ φ
  cases φ with
  | zeroInfinity => exact ⟨localFourierZeroInfinityKernelIdentification ℓ ψ⟩
  | infinityZero => exact ⟨localFourierInfinityZeroKernelIdentification ℓ ψ⟩
  | infinityInfinity => exact ⟨localFourierInfinityInfinityKernelIdentification ℓ ψ⟩

end Langlands.Henniart.Laumon
