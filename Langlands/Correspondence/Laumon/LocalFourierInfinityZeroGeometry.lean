import Langlands.Correspondence.Laumon.LocalFourierComparison
import Langlands.Correspondence.Laumon.EndChartEtale
import Langlands.Correspondence.Laumon.FourierEndChartPullbacks

/-!
# Cartesian squares of the infinity-to-zero Fourier chart

The map from the product of end traits to the global Fourier chart is the base change
of the source end map. The inverse image of the affine source chart is the punctured
source trait times the target trait. The map on this open has coordinates `1/t` and `t'`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The source projection of the chart map is induced by the source end map. -/
theorem localFourierGlobalChartMap_projective (φ : LocalFourierPhase) :
    localFourierGlobalChartMap k φ ≫ pullback.fst (φ.globalProjection k) (φ.globalTargetMap k) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom =
      localFourierSource k ≫ endTraitToProjectiveLine k φ.sourceEnd := by
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom)
    (pullback.lift_fst _ _ _ :
      localFourierGlobalChartMap k φ ≫ pullback.fst _ _ = _)).trans (IsPullback.lift_fst _ _ _ _)

/-- The target projection of the chart map is induced by the target end map. -/
theorem localFourierGlobalChartMap_target (φ : LocalFourierPhase) :
    localFourierGlobalChartMap k φ ≫ pullback.fst (φ.globalProjection k) (φ.globalTargetMap k) ≫
        φ.globalProjection k =
      localFourierChart k ≫ φ.globalTargetMap k := by
  rw [pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ φ.globalTargetMap k) (localFourierGlobalChartMap_comp k φ)

/-- The chart map of a local Fourier phase is the base change of the source end map. -/
theorem isPullback_localFourierGlobalChartMap (φ : LocalFourierPhase) :
    IsPullback (localFourierGlobalChartMap k φ) (localFourierSource k)
      (pullback.fst (φ.globalProjection k) (φ.globalTargetMap k) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom)
      (endTraitToProjectiveLine k φ.sourceEnd) := by
  have hg := (IsPullback.of_hasPullback (φ.globalProjection k) (φ.globalTargetMap k)).paste_horiz
    (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom)
  rw [LocalFourierPhase.globalTargetMap_over] at hg
  apply IsPullback.of_right ?_ (localFourierGlobalChartMap_projective k φ) hg.flip
  rw [show pullback.snd (φ.globalProjection k) (φ.globalTargetMap k) = φ.globalChart k from rfl,
    localFourierGlobalChartMap_comp, endTraitToProjectiveLine_over]
  exact (IsPullback.of_hasPullback (endTraitBase k) (endTraitBase k)).flip

/-- The map from the product of local end traits to the arithmetic global chart is weakly
étale. -/
theorem weaklyEtale_localFourierGlobalChartMap (φ : LocalFourierPhase) :
    WeaklyEtale (localFourierGlobalChartMap k φ) :=
  MorphismProperty.of_isPullback (P := @WeaklyEtale)
    (isPullback_localFourierGlobalChartMap k φ).flip
    (weaklyEtale_endTraitToProjectiveLine k φ.sourceEnd)

set_option quotPrecheck false

local notation "p" => finiteFourierProjection k
local notation "b" => finiteFourierTargetTrait k k (0 : k)
local notation "j" => (fourierProjectionCompactification k).i
local notation "a" => ProjectiveLine.affineChart (Spec (.of k))
local notation "P" => ProjectiveSpace.map (ULift (Fin 2)) (fourierLine k).hom
local notation "m" => localFourierGlobalChartMap k LocalFourierPhase.infinityZero ≫ pullback.fst p b
local notation "j₀" => LocalFourierPhase.inclusion k LocalFourierPhase.infinityZero
local notation "q" => LocalFourierPhase.planeMap k LocalFourierPhase.infinityZero
local notation "r" => pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity)

/-- The source coordinate on the affine part of the local chart is `1/t`. -/
theorem localFourierInfinityZeroPlaneMap_fst :
    q ≫ affinePlane.fst k = r ≫ puncturedEndToLine k .infinity :=
  pullback.lift_fst _ _ _

private theorem localFourierInfinityZeroPlaneMap_snd :
    q ≫ affinePlane.snd k = j₀ ≫ localFourierChart k ≫ endTraitToChart k .dualZero :=
  pullback.lift_snd _ _ _

/-- The open `η × T'` in the local chart is the inverse image of `A × A'` in the compactified
global chart, with the pullback of the Fourier pairing given by `t'/t`. -/
theorem isPullback_localFourierInfinityZeroPlaneMap : IsPullback q j₀ j m := by
  have h := isPullback_fourierProjectionCompactification_source k
  have hm : m ≫ P = localFourierSource k ≫ endTraitToProjectiveLine k .infinity := by
    exact (Category.assoc _ _ _).trans
      (localFourierGlobalChartMap_projective k LocalFourierPhase.infinityZero)
  have hp : m ≫ p = localFourierChart k ≫ b := by
    exact (Category.assoc _ _ _).trans
      (localFourierGlobalChartMap_target k LocalFourierPhase.infinityZero)
  have hj : j ≫ p = affinePlane.snd k := (fourierProjectionCompactification k).comm.symm
  have hj₀ : j₀ ≫ localFourierSource k = r ≫ puncturedEndToTrait k .infinity :=
    pullback.condition
  have hw : q ≫ j = j₀ ≫ m := by
    apply (ProjectiveSpace.isPullback_map (ULift.{u} (Fin 2)) (fourierLine k).hom).hom_ext
    · change (q ≫ j) ≫ P = (j₀ ≫ m) ≫ P
      calc
        _ = (q ≫ affinePlane.fst k) ≫ a :=
          (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) h.w.symm).trans
            (Category.assoc _ _ _).symm)
        _ = (r ≫ puncturedEndToTrait k .infinity) ≫ endTraitToProjectiveLine k .infinity := by
          simp only [localFourierInfinityZeroPlaneMap_fst, Category.assoc,
            (isPullback_puncturedEndToLine_infinity k).w]
        _ = _ := by
          rw [← hj₀]
          exact (Category.assoc _ _ _).trans
            ((Category.assoc _ _ _).trans (congrArg (j₀ ≫ ·) hm)).symm
    · change (q ≫ j) ≫ p = (j₀ ≫ m) ≫ p
      refine (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hj).trans ?_)
      refine (localFourierInfinityZeroPlaneMap_snd k).trans ?_
      exact (congrArg (fun x ↦ j₀ ≫ localFourierChart k ≫ x)
        (finiteFourierTargetTrait_origin k).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (j₀ ≫ ·) hp)).symm
  apply IsPullback.of_right ?_ hw h
  rw [localFourierInfinityZeroPlaneMap_fst, hm]
  exact (IsPullback.of_hasPullback (localFourierSource k)
    (puncturedEndToTrait k .infinity)).flip.paste_horiz (isPullback_puncturedEndToLine_infinity k)

/-- The chart maps from the product of local end traits to the arithmetic global charts are
weakly étale, and on the infinity-to-zero chart the open `η × T'` is the inverse image of the
affine Fourier plane. -/
def LocalFourierInfinityZeroGeometryStatement : Prop :=
  ∀ (k : Type u) [Field k],
    (∀ φ : LocalFourierPhase, WeaklyEtale (localFourierGlobalChartMap k φ)) ∧
    IsPullback (LocalFourierPhase.planeMap k LocalFourierPhase.infinityZero)
      (LocalFourierPhase.inclusion k LocalFourierPhase.infinityZero)
      (fourierProjectionCompactification k).i
      (localFourierGlobalChartMap k LocalFourierPhase.infinityZero ≫
        pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k)))

/-- The chart maps are weakly étale and the infinity-to-zero affine open is Cartesian. -/
theorem localFourierInfinityZeroGeometry : LocalFourierInfinityZeroGeometryStatement.{u} :=
  fun k _ ↦ ⟨weaklyEtale_localFourierGlobalChartMap k,
    isPullback_localFourierInfinityZeroPlaneMap k⟩

end Langlands.Henniart.Laumon
