import Langlands.GroupScheme.KottwitzLinearStabilization
import Langlands.LocalField.FiniteExtensionModuleTopology
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ShrinkTransport

/-! # From linear to topological norm stabilization -/

noncomputable section
universe u
namespace Langlands.GroupScheme.KottwitzHilbert.LinearStabilization
open LocalField.FiniteExtension

private def prodEquiv {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] [AddZeroClass A] [AddZeroClass B] [AddZeroClass C] [AddZeroClass D]
    (a : A ≃ₜ+ B) (b : C ≃ₜ+ D) : (A × C) ≃ₜ+ (B × D) where
  __ := a.toAddEquiv.prodCongr b.toAddEquiv
  continuous_toFun := a.continuous.prodMap b.continuous
  continuous_invFun := a.symm.continuous.prodMap b.symm.continuous

variable {K X Y : Type u} [Field K] [TopologicalSpace K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

private def asContinuous [TopologicalSpace X] [TopologicalSpace Y]
    [IsModuleTopology K X] [IsModuleTopology K Y] (e : X ≃ₗ[K] Y) : X ≃ₜ+ Y where
  __ := e.toAddEquiv
  continuous_toFun := by
    have := IsModuleTopology.toContinuousAdd K Y
    exact IsModuleTopology.continuous_of_linearMap e.toLinearMap
  continuous_invFun := by
    have := IsModuleTopology.toContinuousAdd K X
    exact IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap

section Transport
variable {E : Type u} [Field E] [Algebra K E] [TopologicalSpace E]
  {F : Type} [Field F] [TopologicalSpace F] {Z : Type u} [AddCommGroup Z] [TopologicalSpace Z]

private def toLarge (e : E ≃+* F) (he : Continuous e) (hi : Continuous e.symm) : F ≃ₜ+ E where
  __ := e.symm.toAddEquiv
  continuous_toFun := hi
  continuous_invFun := he

omit [TopologicalSpace K] [Module K X] in
private lemma pull [TopologicalSpace X] (e : E ≃+* F) (he : Continuous e) (hi : Continuous e.symm)
    (a : Z ≃ₜ+ X) (f : X → K) (l : E →ₗ[K] K) (d t : Eˣ) :
    let b := toLarge e he hi
    extendForm f l d t ∘ (prodEquiv a (prodEquiv b b)) =
      addNorm (f ∘ a) (l.toAddMonoidHom.comp e.symm.toRingHom.toAddMonoidHom)
        (Units.map e.toMonoidHom d) (Units.map e.toMonoidHom t) := by
  funext z
  change f (a z.1) + l ((t : E) * ((e.symm z.2.1) ^ 2 - (d : E) * (e.symm z.2.2) ^ 2)) =
    f (a z.1) + l (e.symm (e t * (z.2.1 ^ 2 - e d * z.2.2 ^ 2)))
  simp only [map_mul e.symm, map_sub e.symm, map_pow e.symm, e.symm_apply_apply]

end Transport

variable [CharZero K] [ValuativeRel K] [IsNonarchimedeanLocalField K]

theorem continuous {r : ℕ} {f : X → K} {g : Y → K} (h : LinearStabilization r f g) :
    ∀ [TopologicalSpace X] [TopologicalSpace Y] [IsModuleTopology K X] [IsModuleTopology K Y]
      {Z : Type u} [AddCommGroup Z] [TopologicalSpace Z] (a : Z ≃ₜ+ X) (b : Z ≃ₜ+ Y),
      NormStabilization r (f ∘ a) (g ∘ b) := by
  induction h with
  | isometry i hi =>
    intro _ _ _ _ Z _ _ a b
    refine .isometry ((a.trans (asContinuous i)).trans b.symm) (fun z => ?_)
    simp only [Function.comp_apply, ContinuousAddEquiv.trans_apply,
      ContinuousAddEquiv.apply_symm_apply, hi]
    rfl
  | @step A B _ _ _ _ k f g E _ _ _ l hs d t ht _ ih =>
    intro _ _ _ _ Z _ _ a b
    let : TopologicalSpace E := moduleTopology K E
    have : IsModuleTopology K E := ⟨rfl⟩
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    let : ValuativeRel E := valuativeRel K E
    have : IsNonarchimedeanLocalField E := isLocalField_of_isModuleTopology K E
    let : Small.{0} E := LocalFieldTheory.smallLocalField E
    let : ValuativeRel (Shrink.{0} E) := LocalFieldTheory.shrinkLocalFieldValuativeRel E
    have : IsNonarchimedeanLocalField (Shrink.{0} E) :=
      LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField E
    let e : E ≃+* Shrink.{0} E := (Shrink.ringEquiv E).symm
    have he : Continuous e := (Shrink.homeomorph E).continuous
    have hi : Continuous e.symm := (Shrink.homeomorph E).symm.continuous
    have : CharZero (Shrink.{0} E) := RingHom.charZero e.symm.toRingHom
    let m := l.toAddMonoidHom.comp e.symm.toRingHom.toAddMonoidHom
    refine .step m ((IsModuleTopology.continuous_of_linearMap l).comp hi)
      (hs.comp e.symm.surjective) (Units.map e.toMonoidHom d) (Units.map e.toMonoidHom t) ?_ ?_
    · rintro ⟨x, y, hxy⟩
      apply ht
      refine ⟨e.symm x, e.symm y, e.injective ?_⟩
      rw [map_sub, map_pow, map_mul, map_pow, e.apply_symm_apply, e.apply_symm_apply]
      exact hxy
    · let p := toLarge e he hi
      have h' := ih (prodEquiv a (prodEquiv p p)) (prodEquiv b (prodEquiv p p))
      rw [pull e he hi a f l d 1, pull e he hi b g l d t, map_one] at h'
      exact h'

end Langlands.GroupScheme.KottwitzHilbert.LinearStabilization
