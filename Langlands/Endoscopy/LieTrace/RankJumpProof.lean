import Langlands.Endoscopy.LieTrace.RankJump
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Determinant

/-! # Transversality and the Euler displacement on a Lie algebra slice -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Module Filter LieAlgebra
open scoped _root_.Topology
universe u v

/-- The adjoint rank is lower semicontinuous, and on the same-rank stratum
an adjoint image near the base point retains its given complement. -/
theorem eventually_adjointRange_compl {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [T1Space F] {L : Type v} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [TopologicalSpace L] [IsModuleTopology F L]
    {z : L} {W : Submodule F L} (hW : IsCompl (ad F L z).range W) :
    ∀ᶠ y in 𝓝 z, finrank F (ad F L z).range ≤ finrank F (ad F L y).range ∧
      (finrank F (ad F L y).range ≤ finrank F (ad F L z).range →
        IsCompl (ad F L y).range W) := by
  let := IsModuleTopology.isTopologicalAddGroup F L
  let A (y : L) := (ad F L y).coprod W.subtype
  have hA (y : L) : (A y).range = (ad F L y).range ⊔ W := by
    simp only [A, LinearMap.range_coprod, Submodule.range_subtype]
  obtain ⟨R, hR⟩ := (A z).exists_rightInverse_of_surjective ((hA z).trans hW.codisjoint.eq_top)
  let b := finBasis F L
  let T (y : L) := (A y).comp R
  let M (y : L) := LinearMap.toMatrix b b (T y)
  have hM : Continuous M := by
    apply continuous_matrix
    intro i j
    simp only [M, LinearMap.toMatrix_apply, T, LinearMap.comp_apply]
    have hc : Continuous fun y => A y (R (b j)) := by
      have h := (IsModuleTopology.continuous_of_linearMap (ad F L (R (b j)).1)).neg
      change Continuous (fun y : L => -⁅(R (b j)).1, y⁆) at h
      simp only [lie_skew] at h
      exact h.add continuous_const
    exact (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp hc
  have hT : T z = 1 := hR
  have hopen : IsOpen {y : L | (M y).det ≠ 0} := isOpen_ne.preimage hM.matrix_det
  have hz : z ∈ {y : L | (M y).det ≠ 0} := by simp [M, hT]
  filter_upwards [hopen.mem_nhds hz] with y hy
  have hdet : IsUnit (LinearMap.toMatrix b b (T y)).det := isUnit_iff_ne_zero.mpr hy
  have htop : (ad F L y).range ⊔ W = ⊤ := by
    rw [← hA, LinearMap.range_eq_top]
    intro x
    obtain ⟨t, ht⟩ := (LinearEquiv.ofIsUnitDet hdet).surjective x
    rw [LinearEquiv.ofIsUnitDet_apply] at ht
    exact ⟨R t, ht⟩
  have hbase := Submodule.finrank_add_eq_of_isCompl hW
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (ad F L y).range W
  rw [htop, finrank_top] at hdim
  refine ⟨by omega, fun hle => isCompl_iff.mpr ⟨?_, codisjoint_iff.mpr htop⟩⟩
  rw [disjoint_iff, ← Submodule.finrank_eq_zero]
  omega

/-- The displacement from the base grading lies in both the transverse space
and the new adjoint image, forcing a rank increase away from the base point. -/
theorem rankJump : RankJumpStatement.{u,v} := by
  intro F _ _ _ _ L _ _ _ _ _ h z f t W hW hstable hweight
  let := IsModuleTopology.isTopologicalAddGroup F L
  have hc : Tendsto (fun w : L => z + w) (𝓝 0) (𝓝 z) := by
    have hadd : Continuous fun w : L => z + w := continuous_const.add continuous_id
    simpa only [add_zero] using hadd.tendsto 0
  filter_upwards [hc.eventually (eventually_adjointRange_compl hW)] with w hw
  rintro hwW hw0 ⟨h', f', t'⟩
  by_contra! hr
  have hin : (2 : F) • w - ⁅h, w⁆ ∈ (ad F L (z + w)).range := by
    refine ⟨h - h', ?_⟩
    rw [ad_apply, ← lie_skew (z + w), sub_lie, t'.lie_h_e_smul F, lie_add,
      t.lie_h_e_smul F, smul_add]
    abel
  have hzero := Submodule.disjoint_def.mp (hw.2 hr).disjoint _ hin
    (W.sub_mem (W.smul_mem _ hwW) (hstable w hwW))
  exact hw0 (hweight w hwW (sub_eq_zero.mp hzero).symm)

end Langlands.Endoscopy.LieTrace
