import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalLevi

/-! # The induction subgroup and the block diagonal projection -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks Filter
open scoped _root_.Topology
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {N : ℕ} {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G}
  {lab : Fin N → ℤ} (P : FlagPair R lab)

local notation "Mat" => Matrix (Fin N) (Fin N) K

/-- Keep precisely the entries within each label block. -/
def blocks (lab : Fin N → ℤ) (X : Mat) : Mat :=
  Matrix.of fun i j => if lab i = lab j then X i j else 0

omit [IsModuleTopology ℝ Mat] in
theorem blocks_diagonal (X : Mat) : IsBlockDiagonal lab (blocks lab X) :=
  fun _ _ h => ite_eq_right h

theorem sub_mem_contraction_iff (X Z : Mat) (hz : IsBlockDiagonal lab Z) :
    X - Z ∈ contractionSpace P.pair.regularUnit ↔ IsUpper lab X ∧ blocks lab X = Z := by
  rw [P.mem_contraction_iff]
  simp only [Matrix.sub_apply, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun i j hij => (h i j hij.le).trans (hz _ _ hij.ne'), ?_⟩
    ext i j
    by_cases he : lab i = lab j
    · exact (ite_eq_left he).trans (h i j he.ge)
    · exact (ite_eq_right he).trans (hz i j he).symm
  · rintro ⟨hu, rfl⟩ i j hij
    rcases hij.eq_or_lt with he | he
    · exact (ite_eq_left he.symm).symm
    · exact (hu i j he).trans (ite_eq_right he.ne').symm

theorem blocks_tendsto {X : Mat} (hu : IsUpper lab X) :
    Tendsto (fun m : ℕ => unitConjugation (P.pair.regularUnit ^ m)⁻¹ X)
      atTop (𝓝 (blocks lab X)) := by
  let : NormedAlgebra ℚ Mat := .restrictScalars ℚ ℝ Mat
  have hc := (P.sub_mem_contraction_iff X _ (blocks_diagonal X)).mpr ⟨hu,rfl⟩
  have hq : Commute (P.pair.regularUnit : Mat) (blocks lab X) := by
    rw [P.pair.coe_regularUnit]
    exact ((P.commute_iff _).mpr (blocks_diagonal X)).exp_left
  have he (m : ℕ) : unitConjugation (P.pair.regularUnit ^ m)⁻¹ (blocks lab X) = blocks lab X := by
    have hpow : Commute ((P.pair.regularUnit ^ m : Matˣ) : Mat) (blocks lab X) := by
      rw [Units.val_pow_eq_pow_val]
      exact hq.pow_left m
    exact (congrArg (unitConjugation (P.pair.regularUnit ^ m)⁻¹)
      (unitConjugation_eq_self hpow).symm).trans (unitConjugation_inv_apply _ _)
  have ht := (mem_contractionSpace.mp hc).add_const (blocks lab X)
  simpa only [map_sub, he, sub_add_cancel, zero_add] using ht

include P in
/-- Conjugation leaves the determinant unchanged throughout the limit. -/
theorem blocks_det {X : Mat} (hu : IsUpper lab X) : (blocks lab X).det = X.det := by
  have h := (continuous_id.matrix_det.tendsto (blocks lab X)).comp (P.blocks_tendsto hu)
  have h' : Tendsto (fun _ : ℕ => X.det) atTop (𝓝 (blocks lab X).det) := by
    simpa only [Function.comp_def, id, unitConjugation_apply, Matrix.det_units_conj] using h
  exact tendsto_nhds_unique h' tendsto_const_nhds

include P in
theorem exists_blocks {g : G} (hu : IsUpper lab (R.toUnits g).val) :
    ∃ z : G, (R.toUnits z).val = blocks lab (R.toUnits g).val := by
  have hu' : IsUnit (blocks lab (R.toUnits g).val) := by
    rw [Matrix.isUnit_iff_isUnit_det, P.blocks_det hu]
    exact Matrix.isUnits_det_units _
  let D := hu'.unit
  have ht : Tendsto (fun m : ℕ => MulAut.conj (P.pair.regularUnit ^ m)⁻¹ (R.toUnits g))
      atTop (𝓝 D) := by
    have he : _root_.Topology.IsEmbedding (Units.val : Matˣ → Mat) :=
      (Units.isOpenEmbedding_val (R := Mat)).isEmbedding
    rw [he.tendsto_nhds_iff]
    exact P.blocks_tendsto hu
  have hd : D ∈ R.toUnits.range := by
    apply R.isClosed_range.mem_of_tendsto ht
    filter_upwards with m
    have hq := R.toUnits.range.inv_mem (R.toUnits.range.pow_mem P.pair.regularUnit_mem_range m)
    exact R.toUnits.range.mul_mem (R.toUnits.range.mul_mem hq (show R.toUnits g ∈ R.toUnits.range
      from ⟨g,rfl⟩)) (R.toUnits.range.inv_mem hq)
  obtain ⟨z,hz⟩ := hd
  exact ⟨z, (congrArg Units.val hz).trans hu'.unit_spec⟩

/-- Exact membership test, including when the group centralizer of the regular
matrix is larger than the group Levi. -/
theorem mem_induction_iff (g : G) : g ∈ P.pair.inductionSubgroup ↔
    IsUpper lab (R.toUnits g).val ∧
    ∃ z ∈ P.pair.leviSubgroup, (R.toUnits z).val = blocks lab (R.toUnits g).val := by
  constructor
  · intro h
    rw [SmoothModel.induction_eq_inducing] at h
    obtain ⟨z,hz,n,hn,rfl⟩ := P.pair.exists_eq_mul_of_mem_inducingSubgroup h
    have hc := P.pair.mul_sub_left_mem_contractionSpace (P.pair.toUnits_mem_leviUnits_iff.mpr hz)
      (P.pair.toUnits_mem_contractUnits_iff.mpr hn)
    rw [map_mul]
    rw [P.sub_mem_contraction_iff _ _ (P.block_of_mem_levi hz)] at hc
    exact ⟨hc.1,z,hz,hc.2.symm⟩
  · rintro ⟨hu,z,hz,he⟩
    have hc := (P.sub_mem_contraction_iff _ _ (P.block_of_mem_levi hz)).mpr ⟨hu,he.symm⟩
    have hl := P.pair.commute_regularUnit_val
      (P.pair.toUnits_mem_leviUnits_iff.mpr (P.pair.leviSubgroup.inv_mem hz))
    have hn : z⁻¹ * g ∈ P.pair.nilradicalSubgroup := by
      rw [← P.pair.toUnits_mem_contractUnits_iff, P.pair.mem_contractUnits_iff_sub_one]
      refine ⟨⟨_,rfl⟩, ?_⟩
      simpa only [map_mul, map_inv, Units.val_mul, mul_sub, Units.inv_mul] using
        mul_mem_contractionSpace_of_commute hc hl
    simpa only [mul_inv_cancel_left] using P.pair.inductionSubgroup.mul_mem
      (P.pair.leviSubgroup_le_inductionSubgroup hz) (P.pair.nilradicalSubgroup_le_inductionSubgroup hn)

theorem mem_induction_iff_of_levi
    (hl : ∀ z, IsBlockDiagonal lab (R.toUnits z).val → z ∈ P.pair.leviSubgroup) (g : G) :
    g ∈ P.pair.inductionSubgroup ↔ IsUpper lab (R.toUnits g).val := by
  rw [P.mem_induction_iff]
  refine and_iff_left_of_imp fun hu => ?_
  obtain ⟨z,hz⟩ := P.exists_blocks hu
  exact ⟨z,hl _ (hz.symm ▸ blocks_diagonal _),hz⟩

theorem mem_induction_iff_of_scalar (hs : P.HasScalarSplit) (g : G) :
    g ∈ P.pair.inductionSubgroup ↔ IsUpper lab (R.toUnits g).val :=
  P.mem_induction_iff_of_levi (fun z => (P.mem_levi_iff_of_scalar hs z).mpr) g

theorem mem_induction_iff_shape (hs : P.HasScalarSplit) (hl : Monotone lab) (g : G) :
    g ∈ P.pair.inductionSubgroup ↔ R.toUnits g ∈ (shape lab).parabolic K := by
  rw [P.mem_induction_iff_of_scalar hs, mem_parabolic_iff K hl]

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
