import Langlands.Representation.RealReductive.RegularCompactConjugation
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-! # The transverse determinant on the split summand -/

noncomputable section

open Langlands.LinearLieGroup Set Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem continuous_det_of_continuous_apply {S V : Type*} [TopologicalSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (T : S → Module.End ℝ V) (hT : ∀ X, Continuous fun s => T s X) :
    Continuous fun s => (T s).det := by
  let b := Module.finBasis ℝ V
  simp_rw [← LinearMap.det_toMatrix b]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [LinearMap.toMatrix_apply]
  exact (b.coord i).continuous_of_finiteDimensional.comp (hT (b j))

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The maximal compact subgroup's adjoint action restricted to the split summand. -/
def pSpaceAdjoint (k : R.maximalCompact) : Module.End ℝ R.pSpace :=
  (R.adjoint (k : G)).toLinearMap.restrict (fun _ hX => R.adjoint_mem_pSpace' k hX)

/-- The determinant of `1 - Ad(k)` on the split summand. -/
def compactSplitJacobian (k : R.maximalCompact) : ℝ :=
  LinearMap.det (1 - R.pSpaceAdjoint k)

private def pSpaceBilinForm : LinearMap.BilinForm ℝ R.pSpace :=
  let i := R.lieAlgebra.toSubmodule.subtype.comp R.pSpace.subtype
  (involutionTraceForm R.dagger).compl₁₂ i i

private theorem pSpaceBilinForm_pos {X : R.pSpace} (hX : X ≠ 0) :
    0 < R.pSpaceBilinForm X X :=
  involutionTraceForm_self_pos R.dagger_isPositive
    (fun h => hX (Subtype.ext (Subtype.ext h)))

private theorem pSpaceBilinForm_invariant (k : R.maximalCompact) (X Y : R.pSpace) :
    R.pSpaceBilinForm (R.pSpaceAdjoint k X) (R.pSpaceAdjoint k Y) =
      R.pSpaceBilinForm X Y :=
  R.isInvariantPositiveForm_compactToUnits_range.conj _ ⟨k, rfl⟩ (X : A) (Y : A)

private theorem pSpaceAdjoint_inv_apply (k : R.maximalCompact) (X : R.pSpace) :
    R.pSpaceAdjoint k (R.pSpaceAdjoint k⁻¹ X) = X := by
  apply Subtype.ext
  change R.adjoint (k : G) (R.adjoint (k : G)⁻¹ X) = X.val
  rw [map_inv]
  exact (R.adjoint (k : G)).apply_symm_apply X.val

/-- The split determinant is unchanged by inversion, since the invariant trace form
identifies the adjoints at inverse compact elements with dual operators. -/
theorem compactSplitJacobian_inv (k : R.maximalCompact) :
    R.compactSplitJacobian k⁻¹ = R.compactSplitJacobian k := by
  let B := R.pSpaceBilinForm
  have hB : B.Nondegenerate := ⟨fun X h => by
    by_contra hX
    exact (ne_of_gt (R.pSpaceBilinForm_pos hX)) (h X), fun X h => by
    by_contra hX
    exact (ne_of_gt (R.pSpaceBilinForm_pos hX)) (h X)⟩
  let e := B.toDual hB
  let T : Module.End ℝ R.pSpace := 1 - R.pSpaceAdjoint k
  let U : Module.End ℝ R.pSpace := 1 - R.pSpaceAdjoint k⁻¹
  have h (X Y : R.pSpace) :
      B (R.pSpaceAdjoint k⁻¹ X) Y = B X (R.pSpaceAdjoint k Y) := by
    have he := R.pSpaceBilinForm_invariant k (R.pSpaceAdjoint k⁻¹ X) Y
    rw [R.pSpaceAdjoint_inv_apply] at he
    exact he.symm
  have hconj : e.conj U = T.dualMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨X, rfl⟩ := e.surjective x
    apply LinearMap.ext
    intro Y
    change (e.conj U) (e X) Y = _
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change B (X - R.pSpaceAdjoint k⁻¹ X) Y = B X (Y - R.pSpaceAdjoint k Y)
    rw [map_sub, LinearMap.sub_apply, map_sub, h]
  calc
    U.det = (e.conj U).det := (LinearMap.det_conj U e).symm
    _ = T.det := by rw [hconj, LinearMap.det_dualMap]

/-- The split determinant varies continuously on the maximal compact subgroup. -/
theorem continuous_compactSplitJacobian : Continuous R.compactSplitJacobian := by
  apply continuous_det_of_continuous_apply
  intro X
  have hu : Continuous (fun k : R.maximalCompact => R.toUnits (k : G)) :=
    R.isEmbedding.continuous.comp continuous_subtype_val
  have hc : Continuous fun k : R.maximalCompact => (R.pSpaceAdjoint k X : A) :=
    ((Units.continuous_val.comp hu).mul continuous_const).mul
      (Units.continuous_val.comp hu.inv)
  have hX : Continuous fun k : R.maximalCompact => R.pSpaceAdjoint k X :=
    IsEmbedding.subtypeVal.continuous_iff.mpr (IsEmbedding.subtypeVal.continuous_iff.mpr hc)
  exact continuous_const.sub hX

/-- The split determinant is positive when the fixed algebra lies in the compact summand. -/
theorem compactSplitJacobian_pos {k : R.maximalCompact}
    (hk : R.fixedSubalgebra (k : G) ≤ R.realKAlgebra) : 0 < R.compactSplitJacobian k := by
  let T : ℝ → Module.End ℝ R.pSpace := fun r => 1 - r • R.pSpaceAdjoint k
  let D : ℝ → ℝ := fun r => (T r).det
  have hD : Continuous D := continuous_det_of_continuous_apply T fun _ =>
    continuous_const.sub (continuous_id.smul continuous_const)
  have hD0 : D 0 = 1 := by
    change LinearMap.det (1 - (0 : ℝ) • R.pSpaceAdjoint k) = 1
    rw [zero_smul, sub_zero (1 : Module.End ℝ R.pSpace)]
    exact LinearMap.det_id
  have hD1 : D 1 = R.compactSplitJacobian k := by simp [D, T, compactSplitJacobian]
  have hne (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : D r ≠ 0 := by
    intro hz
    apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
    rw [LinearMap.ker_eq_bot']
    intro X hX
    change X - r • R.pSpaceAdjoint k X = 0 at hX
    have he := sub_eq_zero.mp hX
    by_contra hX0
    rcases lt_or_eq_of_le hr.2 with hr1 | rfl
    · let B := R.pSpaceBilinForm
      have h := congrArg₂ (fun W Z : R.pSpace => B W Z) he he
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, B,
        R.pSpaceBilinForm_invariant] at h
      have hr2 : r * r < 1 := by
        simpa using (mul_lt_mul' hr.2 hr1 hr.1 (zero_lt_one : (0 : ℝ) < 1))
      nlinarith [mul_pos (sub_pos.mpr hr2) (R.pSpaceBilinForm_pos hX0)]
    · rw [one_smul] at he
      have hfix : R.adjoint (k : G) X = X.val := congrArg Subtype.val he.symm
      exact hX0 (Subtype.ext ((Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint) _
        (hk (R.mem_fixedSubalgebra.mpr hfix)) X.property))
  by_contra! h
  obtain ⟨r, hr, hDr⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hD.continuousOn
    (show (0 : ℝ) ∈ Icc (D 1) (D 0) by rw [hD0, hD1]; exact ⟨h, zero_le_one⟩)
  exact hne r hr hDr

/-- Extending `1 - Ad(k)` on the split summand by the identity on the compact summand
has the same determinant. -/
theorem compactSplitJacobian_eq_det (k : R.maximalCompact) :
    R.compactSplitJacobian k =
      LinearMap.det ((1 : Module.End ℝ R.lieAlgebra) -
        (R.maximalCompactAdjoint k).toLinearMap ∘ₗ
          (R.pSpace.subtype ∘ₗ
            Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
              R.isCompl_realKAlgebra_pSpace.symm)) := by
  let e := Submodule.prodEquivOfIsCompl R.realKAlgebra.toSubmodule R.pSpace
    R.isCompl_realKAlgebra_pSpace
  let P := Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
    R.isCompl_realKAlgebra_pSpace.symm
  let T : Module.End ℝ R.lieAlgebra := 1 - (R.maximalCompactAdjoint k).toLinearMap ∘ₗ
    (R.pSpace.subtype ∘ₗ P)
  let U : Module.End ℝ (R.realKAlgebra.toSubmodule × R.pSpace) :=
    LinearMap.id.prodMap (1 - R.pSpaceAdjoint k)
  have hconj : e.conj U = T := by
    apply LinearMap.ext
    intro X
    obtain ⟨⟨Y, Z⟩, rfl⟩ := e.surjective X
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    have hP : P (e (Y, Z)) = Z := by
      change P ((Y : R.lieAlgebra) + Z) = Z
      rw [map_add, Submodule.projectionOnto_apply_right, Submodule.projectionOnto_apply_left,
        zero_add]
    change (Y : R.lieAlgebra) + (Z - R.pSpaceAdjoint k Z : R.pSpace).val =
      (Y : R.lieAlgebra) + Z - R.maximalCompactAdjoint k (P (e (Y, Z)))
    rw [hP]
    change (Y : R.lieAlgebra) + (Z.val - R.adjoint (k : G) Z) =
      Y.val + Z.val - R.adjoint (k : G) Z
    abel
  have hU : U.det = R.compactSplitJacobian k := by
    change (LinearMap.id.prodMap (1 - R.pSpaceAdjoint k) :
      Module.End ℝ (R.realKAlgebra.toSubmodule × R.pSpace)).det = (1 - R.pSpaceAdjoint k).det
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  exact hU.symm.trans ((LinearMap.det_conj U e).symm.trans (congrArg LinearMap.det hconj))

end Langlands.RealReductive.RealReductiveGroup
