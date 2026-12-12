import Langlands.Covering.KazhdanPatterson.KPTemperedRefinement
import Langlands.Representation.Classification.MaximalConeLifting

/-! # Unitary lifts of scalar tuples through refinement -/

noncomputable section

namespace Langlands.KazhdanPatterson.TemperedSummand

open GeneralLinear (BlockShape scalar)
open Geometric (BlockRefinement)
open Aubert.General
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (B : BlockShape r)
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (leviPreimage B σ) V)

/-- A tuple of scalars has a central lift acting by a unit scalar. -/
def UnitLift (a : Fin B.length → Fˣ) : Prop :=
  ∃ z : Subgroup.center (leviPreimage B σ), projection σ z.val.val = B.blockScalar F a ∧
    ActsByUnit ρ z.val

section Algebra

variable {σ B ρ} {a b : Fin B.length → Fˣ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem UnitLift.mul (ha : UnitLift σ B ρ a) (hb : UnitLift σ B ρ b) : UnitLift σ B ρ (a * b) := by
  obtain ⟨x, hx, s, hs, hsx⟩ := ha
  obtain ⟨y, hy, t, ht, hty⟩ := hb
  refine ⟨x * y, ?_, s * t, by rw [norm_mul, hs, ht, one_mul], fun v => ?_⟩
  · change projection σ (x.val.val * y.val.val) = _
    rw [map_mul, hx, hy, map_mul]
  · change ρ (x.val * y.val) v = _
    rw [map_mul, Module.End.mul_apply, hsx, hty, mul_smul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem UnitLift.inv (ha : UnitLift σ B ρ a) : UnitLift σ B ρ a⁻¹ := by
  obtain ⟨x, hx, s, hs, hsx⟩ := ha
  refine ⟨x⁻¹, ?_, s⁻¹, by rw [norm_inv, hs, inv_one], fun v => ?_⟩
  · change projection σ x.val.val⁻¹ = _
    rw [map_inv, hx, map_inv]
  · have hs₀ : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
    have he := hsx (ρ x.val⁻¹ v)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at he
    exact (inv_smul_smul₀ hs₀ _).symm.trans (congrArg (s⁻¹ • ·) he.symm)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem UnitLift.quotient [TopologicalSpace (leviPreimage B σ)]
    {X Y : SmoothRep.{0, 0, 0} ℂ (leviPreimage B σ)}
    (ha : UnitLift σ B X.representation a) (hq : Y.IsQuotient X) :
    UnitLift σ B Y.representation a := by
  obtain ⟨x, hx, s, hs, hsx⟩ := ha
  exact ⟨x, hx, s, hs, acts_of_quotient hq x.val s hsx⟩

end Algebra

set_option quotPrecheck false
local notation "u₀" => (LocalFieldData.ofInstances F).uniformizerUnit ^ n

/-- Reformulate the block tests using projected scalar tuples. -/
theorem unitBlocks_iff : UnitBlocks σ B ρ ↔
    ∀ i : Fin B.length, UnitLift σ B ρ (fun j => if j = i then u₀ else 1) := by
  have he (i j : Fin B.length) :
      scalar (n := B.size j) (if j = i then (LocalFieldData.ofInstances F).uniformizerUnit else 1) ^ n =
        scalar (if j = i then u₀ else 1) := by split <;> simp [map_pow]
  constructor
  · intro h i
    obtain ⟨z, hz, hu⟩ := h i
    refine ⟨z, ?_, hu⟩
    rw [← leviEmbedding_coveredLeviBlockProjection]
    exact congrArg (B.leviEmbedding F) (funext fun j => (hz j).trans (he i j))
  · intro h i
    obtain ⟨z, hz, hu⟩ := h i
    refine ⟨z, fun j => ?_, hu⟩
    rw [← leviEmbedding_coveredLeviBlockProjection] at hz
    exact (congrFun (B.leviEmbedding_injective F hz) j).trans (he i j).symm

/-- Test the simultaneous action in any selected collection of blocks. -/
theorem UnitBlocks.subset (hu : UnitBlocks σ B ρ) (s : Finset (Fin B.length)) :
    UnitLift σ B ρ (fun j => if j ∈ s then u₀ else 1) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, 1, norm_one, ?_⟩
    · change projection σ 1 = _
      simp only [Finset.notMem_empty, ite_false, map_one]
      exact (map_one (B.blockScalar F)).symm
    · intro v
      change ρ 1 v = _
      rw [map_one, Module.End.one_apply, one_smul]
  | @insert i s hi ih =>
    have h := ((unitBlocks_iff σ B ρ).mp hu i).mul ih
    convert h using 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj]

variable (S : BlockRefinement B) (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "C" => B.flatten S
local notation "M" => leviPreimage B σ
local notation "L" => (leviPreimage C σ).subgroupOf M
local notation "R" => refinedCoveredRadical B S n hn (fun a => Subtype.ext a.property) σ
local notation "T" => kpParabolicTriple σ D hn C
local notation "d" => refinedCoveredDecomposition B S σ D hn

set_option maxHeartbeats 1300000 in
/-- A coarse scalar lift retains its unit action on the relative Jacquet module. -/
theorem unitLift_refined (A : letI := D.topology; SmoothRep.{0, 0, 0} ℂ M)
    (a : Fin B.length → Fˣ) (hu : letI := D.topology; UnitLift σ B A.representation a) :
    letI := D.topology
    UnitLift σ C ((refinedCoveredFineJacquetFunctor B S σ D hn).obj A).representation
      (a ∘ B.flattenOuter S) := by
  let := D.topology
  let := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let := D.nonarchimedeanGroup
  let : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  obtain ⟨z, hz, t, ht, hact⟩ := hu
  have hf : projection σ z.val.val = (C).blockScalar F (a ∘ B.flattenOuter S) :=
    hz.trans (BlockShape.leviEmbedding_blockScalarLevi_coarsen F (B.flattenOuter_mono S)
      (B.size_eq_sum_flattenOuter S) a).symm
  let x : leviPreimage C σ := ⟨z.val.val, (C).blockScalarLevi F (a ∘ B.flattenOuter S), hf.symm⟩
  have hx : x ∈ Subgroup.center (leviPreimage C σ) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    let y' : M := ⟨y.val, leviPreimage_flatten_le B S σ y.property⟩
    exact Subtype.ext (congrArg (Subtype.val : M → σ.Extension) (Subgroup.mem_center_iff.mp z.property y'))
  refine ⟨⟨x, hx⟩, hf, t, ht, ?_⟩
  let m : L := ⟨z.val, x.property⟩
  have hR : IsClosed (R : Set M) := (T).closed_U.preimage continuous_subtype_val
  change ∀ v, ((normalizedJacquetFunctor R L hR (d).levi_le_normalizer).obj A).representation m v = t • v
  intro v
  obtain ⟨w, rfl⟩ := Jacquet.Localization.mk_surjective A.representation R 1 v
  rw [normalizedJacquetFunctor_obj_apply_of_mem_center R L hR (d).levi_le_normalizer A m z.property]
  exact (congrArg (Jacquet.Localization.mk A.representation R 1) (hact w)).trans (map_smul _ _ _)

end Langlands.KazhdanPatterson.TemperedSummand
