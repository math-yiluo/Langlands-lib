import Langlands.Representation.RealReductive.ParabolicContraction
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! # The nilradical and the contracting subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Langlands.Shimura
open scoped Function

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private def splitAd : P.splitPart →ₗ[ℝ] Module.End ℝ R.lieAlgebra :=
  (LieAlgebra.ad ℝ R.lieAlgebra).toLinearMap.comp (Submodule.inclusion P.splitPart_le)

private theorem splitAd_commute (H K : P.splitPart) : Commute (P.splitAd H) (P.splitAd K) := by
  let H' : R.lieAlgebra := ⟨H, P.splitPart_le H.property⟩
  let K' : R.lieAlgebra := ⟨K, P.splitPart_le K.property⟩
  have h : ⁅H', K'⁆ = 0 := Subtype.ext (sub_eq_zero.mpr (P.commute H H.property K K.property))
  change Commute (LieAlgebra.ad ℝ R.lieAlgebra H') (LieAlgebra.ad ℝ R.lieAlgebra K')
  apply sub_eq_zero.mp
  change ⁅LieAlgebra.ad ℝ R.lieAlgebra H', LieAlgebra.ad ℝ R.lieAlgebra K'⁆ = 0
  rw [← LieHom.map_lie, h, map_zero]

private theorem positiveEigenspace_le_nilradical (μ : ℝ) (hμ : 0 < μ) :
    (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).eigenspace μ ≤
      P.nilradical.comap R.lieAlgebra.toSubmodule.subtype := by
  let E := (P.splitAd P.regularElement).eigenspace μ
  let T (H : P.splitPart) : E →ₗ[ℝ] E :=
    (P.splitAd H).restrict fun X hX => by
      apply Module.End.mem_eigenspace_iff.mpr
      change P.splitAd P.regularElement (P.splitAd H X) = μ • P.splitAd H X
      rw [← Module.End.mul_apply, (P.splitAd_commute P.regularElement H).eq,
        Module.End.mul_apply, Module.End.mem_eigenspace_iff.mp hX, map_smul]
  let f := R.lieAlgebra.toSubmodule.subtype.comp E.subtype
  have hf : Function.Injective f :=
    Subtype.val_injective.comp Subtype.val_injective
  let B := involutionTraceForm R.dagger
  have hpos (X : E) (hX : X ≠ 0) : 0 < B (f X) (f X) :=
    involutionTraceForm_self_pos R.dagger_isPositive (by
      intro h
      exact hX (hf (h.trans (map_zero f).symm)))
  let core : InnerProductSpace.Core ℝ E :=
    { inner := fun X Y => B (f X) (f Y)
      conj_inner_symm := fun X Y => involutionTraceForm_comm R.dagger (f Y) (f X)
      re_inner_nonneg := fun X => by
        by_cases hX : X = 0
        · subst X
          change 0 ≤ B (f 0) (f 0)
          simp
        · exact (hpos X hX).le
      add_left := fun X Y Z => by simp [B]
      smul_left := fun X Y r => by simp [B, smul_eq_mul]
      definite := fun X hX => by
        by_contra h
        exact (hpos X h).ne' hX }
  let := core.toNormedAddCommGroup
  let : SeminormedAddCommGroup E := core.toNormedAddCommGroup.toSeminormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℝ E)
  have hSym (H : P.splitPart) : LinearMap.IsSymmetric (𝕜 := ℝ) (E := E) (T H) := by
    intro X Y
    let x := ((X : R.lieAlgebra) : 𝔸)
    let y := ((Y : R.lieAlgebra) : 𝔸)
    change B ((H : 𝔸) * x - x * H) y = B x ((H : 𝔸) * y - y * H)
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left R.dagger (H : 𝔸) x y,
      involutionTraceForm_mul_right R.dagger (H : 𝔸) x y, P.dagger_eq _ H.property]
  have hComm : Pairwise (Commute on T) := by
    intro H K _
    change T H * T K = T K * T H
    ext X
    exact congrArg (fun f : Module.End ℝ R.lieAlgebra => (f X.val : 𝔸))
      (P.splitAd_commute H K).eq
  have hspan := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hSym hComm
  have hle : (⊤ : Submodule ℝ E) ≤ P.nilradical.comap f := by
    rw [← hspan]
    refine iSup_le fun χ X hX => ?_
    by_cases h0 : X = 0
    · rw [h0]
      exact (P.nilradical.comap f).zero_mem
    have hχ (H : P.splitPart) : P.splitAd H X.val = χ H • X.val :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hX H))
    have hX' : (X : R.lieAlgebra) ≠ 0 := fun h => h0 (Subtype.ext h)
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ hX'
    let α : Module.Dual ℝ P.splitPart := ℓ.comp ((LinearMap.applyₗ X.val).comp P.splitAd)
    have hα (H : P.splitPart) : α H = χ H := by
      change ℓ (P.splitAd H X.val) = χ H
      rw [hχ, map_smul, hℓ, smul_eq_mul, mul_one]
    have hαreg : α P.regularElement = μ := by
      change ℓ (P.splitAd P.regularElement X.val) = μ
      rw [Module.End.mem_eigenspace_iff.mp X.property, map_smul, hℓ, smul_eq_mul, mul_one]
    have hroot : f X ∈ P.rootSpace α := by
      refine Submodule.mem_inf.mpr ⟨X.val.property, (Submodule.mem_iInf _).mpr fun H => ?_⟩
      apply LinearMap.mem_ker.mpr
      apply sub_eq_zero.mpr
      rw [hα]
      exact congrArg (fun Y : R.lieAlgebra => (Y : 𝔸)) (hχ H)
    have hpos : α ∈ P.positiveRoots := by
      refine ⟨⟨?_, ?_⟩, hαreg.symm ▸ hμ⟩
      · intro hz
        have he : α P.regularElement = 0 := DFunLike.congr_fun hz P.regularElement
        exact hμ.ne' (hαreg.symm.trans he)
      · intro hz
        rw [hz, Submodule.mem_bot] at hroot
        exact hX' (Subtype.ext hroot)
    have hleα : P.rootSpace α ≤ P.nilradical :=
      le_iSup_of_le α (le_iSup (fun _ : α ∈ P.positiveRoots => P.rootSpace α) hpos)
    exact hleα hroot
  intro X hX
  exact hle (show (⟨X, hX⟩ : E) ∈ (⊤ : Submodule ℝ E) from Submodule.mem_top)

/-- The sum of the positive root spaces is the contracting subspace in the Lie algebra. -/
theorem nilradical_eq_lieAlgebra_inf_contractionSpace :
    P.nilradical = R.lieAlgebra.toSubmodule ⊓ contractionSpace P.regularUnit := by
  refine le_antisymm (le_inf ?_ P.nilradical_le_contractionSpace) ?_
  · exact iSup_le fun _ => iSup_le fun _ => inf_le_left
  · intro X hX
    have hP : P.regularLie ∈ R.pSpace := R.mem_pSpace.mpr P.dagger_regular
    have he := R.contractionSpace_comap_lieAlgebra hP
    change (contractionSpace P.regularUnit).comap R.lieAlgebra.toSubmodule.subtype = _ at he
    have h : (⟨X, hX.1⟩ : R.lieAlgebra) ∈
        (contractionSpace P.regularUnit).comap R.lieAlgebra.toSubmodule.subtype := hX.2
    rw [he] at h
    have hle : R.iwasawaNilpotentSpace P.regularLie ≤
        P.nilradical.comap R.lieAlgebra.toSubmodule.subtype :=
      iSup_le fun μ : {μ : ℝ // 0 < μ} => P.positiveEigenspace_le_nilradical μ.val μ.property
    exact hle h

/-- A group element belongs to `N` exactly when its image contracts to the identity. -/
theorem toUnits_mem_contractUnits_iff {g : G} :
    R.toUnits g ∈ P.contractUnits ↔ g ∈ P.nilradicalSubgroup := by
  refine ⟨fun h => ?_, P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup⟩
  obtain ⟨Y, hY, he⟩ :=
    (bijOn_expUnit_contractionSubgroup R.isClosed_range P.regularUnit_mem_range).surjOn h
  change Y ∈ lieSubmodule (contractionSubgroup R.toUnits.range P.regularUnit)
    (isClosed_contractionSubgroup R.isClosed_range P.regularUnit) at hY
  rw [lieSubmodule_contractionSubgroup R.isClosed_range, ← R.lieAlgebra_toSubmodule] at hY
  have he' : R.exp ⟨Y, hY.1⟩ = g := R.toUnits_injective ((R.toUnits_exp _).trans he)
  rw [← he']
  exact P.exp_mem_nilradicalSubgroup (P.nilradical_eq_lieAlgebra_inf_contractionSpace ▸ hY)

end Langlands.RealReductive.ParabolicPair
