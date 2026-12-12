import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.GeneralizedCentralCharacterProjection
import Langlands.Representation.RealReductive.HarishChandraTensoring
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Representation.RealReductive.TensorRightDualAdjunction

/-! # The adjoint map for translation of Harish-Chandra modules -/

noncomputable section

open Langlands.Algebra
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w₁ w₂ w₃

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- Tensor product with the diagonal compact action and the tensor Lie action. -/
abbrev tensor (X : GKModule.{u, v, w₁} R) (F : GKModule.{u, v, w₂} R) :
    GKModule.{u, v, max w₁ w₂} R where
  Space := X.Space ⊗[ℂ] F.Space
  compactAction := tensorKRepresentation X.compactAction F.compactAction
  lieAction := tensorLieAction X.lieAction F.lieAction
  compatible := isGKModule_tensor R.harishChandraPair_isCompatible X.compatible F.compatible

/-- The Harish-Chandra module on one joint generalized central eigenspace. -/
abbrev generalizedCentralBlock (X : GKModule.{u, v, w₁} R) (χ : R.envelopingCenter → ℂ)
    (hR : R.IsInnerType) : GKModule.{u, v, w₁} R where
  Space := generalizedEigenspace X.lieAction χ
  compactAction := (generalizedEigenspaceSubrepresentation R χ hR X.compatible).toRepresentation
  lieAction := generalizedEigenspaceLieAction R (d := X.lieAction) χ
  compatible := isGKModule_generalizedEigenspace R χ hR X.compatible

/-- Projection onto a central block intertwines the compact and Lie actions. -/
theorem isIntertwiner_generalizedEigenspaceProjection (X : GKModule.{u, v, w₁} R)
    (χ : R.envelopingCenter → ℂ) (hR : R.IsInnerType)
    (hX : ∀ x, IsEnvelopingCenterFinite R X.lieAction x) :
    X.IsIntertwiner (X.generalizedCentralBlock χ hR) (generalizedEigenspaceProjection χ hX) := by
  constructor
  · intro k x
    apply Subtype.ext
    apply generalizedEigenspaceProjection_apply_map χ hX hX (X.compactAction k) _ x
    intro z y
    have h := rep_lift_eq R X.compatible k z y
    rw [innerTypeEnvelopingCenter A G R hR (k : G) z z.property] at h
    exact h
  · intro Y x
    apply Subtype.ext
    apply generalizedEigenspaceProjection_apply_map χ hX hX (X.lieAction Y) _ x
    intro z y
    rw [← UniversalEnvelopingAlgebra.lift_ι_apply]
    have hz : Commute (UniversalEnvelopingAlgebra.ι ℂ Y)
        (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :=
      (Subalgebra.mem_center_iff.mp z.property) _
    exact DFunLike.congr_fun (hz.map (UniversalEnvelopingAlgebra.lift ℂ X.lieAction)).eq y

/-- A nonzero map out of the translation by `F` of an irreducible `X` gives an embedding of
`X` into the block at its infinitesimal character in the target tensored with the dual of `F`. -/
theorem exists_injective_intertwiner_of_translation (X : GKModule.{u, v, w₁} R)
    (F : GKModule.{u, v, w₂} R) (Y : GKModule.{u, v, w₃} R) [FiniteDimensional ℂ F.Space]
    (hR : R.IsInnerType) (χ : R.envelopingCenter → ℂ) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hfin : ∀ z, IsEnvelopingCenterFinite R (X.tensor F).lieAction z)
    (hX : X.IsIrreducible) (hψ : HasSpecifiedInfinitesimalCharacter R X.lieAction ψ)
    (q : ((X.tensor F).generalizedCentralBlock χ hR).Space →ₗ[ℂ] Y.Space)
    (hq : ((X.tensor F).generalizedCentralBlock χ hR).IsIntertwiner Y q) (hq₀ : q ≠ 0) :
    ∃ i : X.Space →ₗ[ℂ]
        generalizedEigenspace (tensorLieAction Y.lieAction (dualLieRepresentation F.lieAction)) ψ,
      Function.Injective i ∧
      (∀ k x, (i (X.compactAction k x) : Y.Space ⊗[ℂ] Module.Dual ℂ F.Space) =
        tensorKRepresentation Y.compactAction F.compactAction.dual k (i x)) ∧
      ∀ Z x, (i (X.lieAction Z x) : Y.Space ⊗[ℂ] Module.Dual ℂ F.Space) =
        tensorLieAction Y.lieAction (dualLieRepresentation F.lieAction) Z (i x) := by
  let q' : (X.Space ⊗[ℂ] F.Space) →ₗ[ℂ] Y.Space :=
    q.comp (generalizedEigenspaceProjection χ hfin)
  have hp := (X.tensor F).isIntertwiner_generalizedEigenspaceProjection χ hR hfin
  have hq' : (X.tensor F).IsIntertwiner Y q' :=
    ⟨fun k x => (congrArg q (hp.1 k x)).trans (hq.1 k _),
      fun Z x => (congrArg q (hp.2 Z x)).trans (hq.2 Z _)⟩
  have hq'₀ : q' ≠ 0 := by
    intro h
    apply hq₀
    ext x
    have hx := DFunLike.congr_fun h (x : X.Space ⊗[ℂ] F.Space)
    change q (generalizedEigenspaceProjection χ hfin (x : X.Space ⊗[ℂ] F.Space)) = 0 at hx
    exact (congrArg q (generalizedEigenspaceProjection_subtype χ hfin x)).symm.trans hx
  let j := tensorRightDualAdjunction q'
  let d := tensorLieAction Y.lieAction (dualLieRepresentation F.lieAction)
  have hjK : ∀ k x, j (X.compactAction k x) =
      tensorKRepresentation Y.compactAction F.compactAction.dual k (j x) :=
    (tensorRightDualAdjunction_intertwines_compact_iff X.compactAction F.compactAction
      Y.compactAction q').mp hq'.1
  have hjLie : ∀ Z x, j (X.lieAction Z x) = d Z (j x) :=
    (tensorRightDualAdjunction_intertwines_lie_iff X.lieAction F.lieAction
      Y.lieAction q').mp hq'.2
  have hj₀ : j ≠ 0 := by
    intro h
    apply hq'₀
    apply tensorRightDualAdjunction.injective
    rw [map_zero]
    exact h
  have hjInj : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    refine (hX.2 (LinearMap.ker j) ?_ ?_).resolve_right
      (fun h => hj₀ (LinearMap.ker_eq_top.mp h))
    · intro k x hx
      rw [LinearMap.mem_ker, hjK, LinearMap.mem_ker.mp hx, map_zero]
    · intro Z x hx
      rw [LinearMap.mem_ker, hjLie, LinearMap.mem_ker.mp hx, map_zero]
  have hmem (x : X.Space) : j x ∈ generalizedEigenspace d ψ := by
    refine mapsTo_generalizedEigenspace_of_center_intertwines ψ j
      (fun z y => lift_apply_map_of_intertwines X.lieAction d j hjLie z y) ?_
    apply (mem_generalizedEigenspace (π := X.lieAction)
      (χ := (ψ : R.envelopingCenter → ℂ))).mpr
    intro (z : R.envelopingCenter)
    refine ⟨1, ?_⟩
    rw [pow_one, hψ z, Algebra.algebraMap_eq_smul_one, sub_self]
    rfl
  exact ⟨j.codRestrict _ hmem, fun _ _ h => hjInj (congrArg Subtype.val h), hjK, hjLie⟩

end Langlands.RealReductive.GKModule
