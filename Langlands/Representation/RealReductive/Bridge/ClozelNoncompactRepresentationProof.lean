import Langlands.Representation.RealReductive.Bridge.ClozelNoncompactRepresentationStatement
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryHarishChandraModule
import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryStructure
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.CasimirMultiplierTrace
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-! # The finite-length Harish-Chandra module of a unitary representation -/

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem clozelTangent (n : ℕ) (X : (clozelNoncompactUnitary n).lieAlgebra) :
    IsHarrisUnitaryTangent (fun t : ℝ => (clozelNoncompactUnitary n).exp (t • X))
      (HarrisUnitaryLieAlgebra.mk X.val) := by
  have hX : HarrisUnitaryLieAlgebra.mk X.val ∈ harrisUnitaryRealForm n Unit () := by
    apply (mem_zeroReductive_lieAlgebra_iff n X.val).mp
    rw [RealReductiveGroup.zeroReductive_lieAlgebra_eq _ _ (clozelNoncompactUnitary_zeroGroup n)]
    exact X.prop
  have he : (fun t : ℝ => (clozelNoncompactUnitary n).exp (t • X)) =
      harrisUnitaryExpCurve _ hX := by
    funext t
    apply Subtype.ext
    apply Units.ext
    rw [coe_harrisUnitaryExpCurve]
    exact (clozelNoncompactUnitary n).coe_toUnits_exp (t • X)
  rw [he]
  exact isHarrisUnitaryTangent_expCurve _ hX

/-- The irreducible unitary representation has the prescribed finite vectors
as its Harish-Chandra module, with its given Lie action. -/
theorem clozelNoncompactRepresentation : ClozelNoncompactRepresentationStatement := by
  intro n R
  refine ⟨clozelTangent n, ?_⟩
  intro eK eL hk hl P V
  have hadm : IsAdmissibleLC V.action R.maximalCompact :=
    R.isAdmissible_of_isIrreducible_isUnitary (clozelNoncompactHilbert P) P.irreducible P.unitary
  have hs : harishChandraSpace R V = (noncompactFinite n P.action).toSubmodule := by
    rw [harishChandraSpace_eq_kFiniteVectors R V hadm, clozelNoncompactUnitary_maximalCompact]
    rfl
  let v := LinearEquiv.ofEq _ _ hs
  have hv (x : harishChandraSpace R V) : (v x).val = x.val := rfl
  let π := harishChandraLieAction R V
  have h := isHarishChandraModuleOf_harishChandra R V
  refine ⟨hadm, _, π, h, v, ?_, hv, ?_, ?_⟩
  · apply GKModule.hasFiniteLength_of_isIrreducible
    exact (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hadm h).mp P.irreducible
  · intro k x
    apply Subtype.ext
    change P.action k.val x.val = P.action (eK k).val x.val
    rw [hk]
  · have hreal (X : R.lieAlgebra) (x : harishChandraSpace R V) :
        v (π ((1 : ℂ) ⊗ₜ[ℝ] X) x) = P.lie (eL ((1 : ℂ) ⊗ₜ[ℝ] X)) (v x) := by
      have he : eL ((1 : ℂ) ⊗ₜ[ℝ] X) = HarrisUnitaryLieAlgebra.mk X.val := by
        apply HarrisUnitaryLieAlgebra.ext
        rw [hl, one_smul]
        rfl
      apply Subtype.ext
      unfold π
      rw [hv, h.2.1, he]
      apply HasLieDerivativeFrechet.lieDerivativeFrechet_eq
      have hd := P.differentiates _ _ (clozelTangent n X) (v x)
      simpa only [HasLieDerivativeFrechet, zero_smul, RealReductiveGroup.exp_zero, map_one,
        one_apply_eq_self, zero_add] using! hd.tendsto_slope_zero
    intro X x
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      simp only [map_smul, LinearMap.smul_apply]
      exact congrArg (fun y => z • y) (hreal X x)
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end Langlands.RealReductive.Bridge
