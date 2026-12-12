import Langlands.Representation.RealReductive.HarishChandraTranslationAdjunction
import Mathlib.RingTheory.Flat.Basic

/-! # Exactness of Harish-Chandra translation -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- Translation into a central block by a Harish-Chandra tensor factor. -/
abbrev translation (X : GKModule.{u, v, w} R) (F : GKModule.{u, v, w'} R)
    (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType) : GKModule.{u, v, max w w'} R :=
  (X.tensor F).generalizedCentralBlock χ hR

variable {X Y : GKModule.{u, v, w} R} (F : GKModule.{u, v, w'} R)
  {f : X.Space →ₗ[ℂ] Y.Space}

/-- Tensoring an intertwiner with the identity preserves equivariance for both actions. -/
theorem IsIntertwiner.rTensor (hf : X.IsIntertwiner Y f) :
    (X.tensor F).IsIntertwiner (Y.tensor F) (f.rTensor F.Space) := by
  constructor
  · intro k z
    change (f.rTensor F.Space) (tensorKRepresentation X.compactAction F.compactAction k z) =
      tensorKRepresentation Y.compactAction F.compactAction k (f.rTensor F.Space z)
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [tensorKRepresentation_tmul, LinearMap.rTensor_tmul, hf.1]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro Z z
    change (f.rTensor F.Space) (tensorLieAction X.lieAction F.lieAction Z z) =
      tensorLieAction Y.lieAction F.lieAction Z (f.rTensor F.Space z)
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [tensorLieAction_tmul, LinearMap.rTensor_tmul, map_add, hf.2]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private theorem rTensor_intertwines_center (hf : X.IsIntertwiner Y f)
    (z : R.envelopingCenter) (x : (X.tensor F).Space) :
    (f.rTensor F.Space) (UniversalEnvelopingAlgebra.lift ℂ (X.tensor F).lieAction z x) =
      UniversalEnvelopingAlgebra.lift ℂ (Y.tensor F).lieAction z (f.rTensor F.Space x) :=
  lift_apply_map_of_intertwines _ _ _ (hf.rTensor F).2 z x

variable (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType)

/-- The map of translations induced by a Harish-Chandra intertwiner. -/
def translationMap (hf : X.IsIntertwiner Y f) :
    (X.translation F χ hR).Space →ₗ[ℂ] (Y.translation F χ hR).Space :=
  generalizedEigenspaceMap χ (f.rTensor F.Space) (rTensor_intertwines_center F hf)

theorem isIntertwiner_translationMap (hf : X.IsIntertwiner Y f) :
    (X.translation F χ hR).IsIntertwiner (Y.translation F χ hR) (translationMap F χ hR hf) :=
  ⟨fun k x => Subtype.ext ((hf.rTensor F).1 k (x : (X.tensor F).Space)),
    fun Z x => Subtype.ext ((hf.rTensor F).2 Z (x : (X.tensor F).Space))⟩

/-- Translation preserves injections. -/
theorem translationMap_injective (hf : X.IsIntertwiner Y f) (hinj : Function.Injective f) :
    Function.Injective (translationMap F χ hR hf) := by
  intro x y heq
  exact Subtype.ext (Module.Flat.rTensor_preserves_injective_linearMap f hinj
    (congrArg Subtype.val heq))

variable [FiniteDimensional ℂ F.Space]

include hR in
private theorem centerFinite_tensor (hX : X.IsAdmissible) :
    ∀ x, IsEnvelopingCenterFinite R (X.tensor F).lieAction x :=
  isEnvelopingCenterFinite_of_admissible R (X.tensor F).compatible
    (isAdmissibleGKModule_tensor hX F.compatible.2.1)
    (fun k z hz => innerTypeEnvelopingCenter A G R hR (k : G) z hz)

/-- Translation by a finite-dimensional representation preserves short exact sequences
of admissible Harish-Chandra modules in inner type. -/
theorem isShortExact_translation {Z : GKModule.{u, v, w} R} {g : Y.Space →ₗ[ℂ] Z.Space}
    (hX : X.IsAdmissible) (hY : Y.IsAdmissible) (hZ : Z.IsAdmissible)
    (hex : IsShortExact f g) :
    IsShortExact (translationMap F χ hR hex.1) (translationMap F χ hR hex.2.1) := by
  obtain ⟨hf, hg, hinj, hsurj, hex⟩ := hex
  have hfinX := centerFinite_tensor F hR hX
  have hfinY := centerFinite_tensor F hR hY
  have hfinZ := centerFinite_tensor F hR hZ
  refine ⟨isIntertwiner_translationMap F χ hR hf, isIntertwiner_translationMap F χ hR hg,
    translationMap_injective F χ hR hf hinj, ?_, ?_⟩
  · exact generalizedEigenspaceMap_surjective χ hfinY hfinZ (g.rTensor F.Space)
      (rTensor_intertwines_center F hg) (LinearMap.rTensor_surjective F.Space hsurj)
  · have ht := Module.Flat.rTensor_exact F.Space (LinearMap.exact_iff.mpr hex.symm)
    exact (generalizedEigenspaceMap_exact χ hfinX hfinY
      (f.rTensor F.Space) (rTensor_intertwines_center F hf)
      (g.rTensor F.Space) (rTensor_intertwines_center F hg) ht).linearMap_ker_eq.symm

end Langlands.RealReductive.GKModule
