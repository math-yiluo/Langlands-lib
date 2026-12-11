import Langlands.Representation.Archimedean.CoverCompactLieGroup

/-! # Exponential coordinates on the covered maximal compact subgroup -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Filter Function Langlands.LinearLieGroup Multiplicative Set
open scoped ContDiff Manifold _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.compactLieAlgebra
local notation "J" => 𝓘(ℝ, R.compactLieAlgebra)
local notation "eK" => R.compactLieAlgebraLinearEquiv

/-- The lift of the compact exponential, in the model space of the compact
charts. -/
def coverCompactExp (Y : 𝔨) : K :=
  R.compactOneParameter p ((eK).symm Y) (ofAdd 1)

theorem coverCompactExp_eq_coverExp (hp : IsFiniteCentralCover p) (Y : 𝔨) :
    (R.coverCompactExp p Y : E) = R.coverExp p ((eK).symm Y : R.lieAlgebra) := by
  simp only [coverCompactExp, R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp,
    one_smul]

theorem coverCompactExp_smul (hp : IsFiniteCentralCover p) (Y : 𝔨) (t : ℝ) :
    R.coverCompactExp p (t • Y) = R.compactOneParameter p ((eK).symm Y) (ofAdd t) := by
  apply Subtype.ext
  rw [R.coverCompactExp_eq_coverExp p hp, map_smul, R.coe_compactOneParameter p hp,
    R.coverOneParameter_apply p hp]
  exact congrArg (R.coverExp p) (R.realKAlgebra.toSubmodule.subtype.map_smul t ((eK).symm Y))

@[simp] theorem coverCompactExp_zero (hp : IsFiniteCentralCover p) :
    R.coverCompactExp p 0 = 1 := by
  simpa only [zero_smul, ofAdd_zero, map_one] using R.coverCompactExp_smul p hp (0 : 𝔨) 0

theorem coverCompactExp_add_smul (hp : IsFiniteCentralCover p) (Y : 𝔨) (s t : ℝ) :
    R.coverCompactExp p ((s + t) • Y) =
      R.coverCompactExp p (s • Y) * R.coverCompactExp p (t • Y) := by
  simp only [R.coverCompactExp_smul p hp, ofAdd_add, map_mul]

theorem continuous_coverCompactExp (hp : IsFiniteCentralCover p) :
    Continuous (R.coverCompactExp p) := by
  have hl : Continuous (fun Y : 𝔨 => ((eK).symm Y : R.lieAlgebra)) :=
    (R.realKAlgebra.toSubmodule.subtype.continuous_of_finiteDimensional).comp
      (eK).symm.toLinearMap.continuous_of_finiteDimensional
  apply continuous_induced_rng.2
  simpa only [comp_def, R.coverCompactExp_eq_coverExp p hp] using
    (R.continuous_coverExp p hp).comp hl

variable (hp : IsFiniteCentralCover p)

local instance : ChartedSpace 𝔨 R.compactToUnits.range := R.compactRangeChartedSpace

private theorem compactRange_expLieAlgebra :
    IsExpLieAlgebra R.compactToUnits.range R.compactLieAlgebra :=
  isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range

include hp in
private theorem coverCompactToUnits_coverCompactExp (Y : 𝔨) :
    R.coverCompactToUnits p (R.coverCompactExp p Y) =
      R.compactRange_expLieAlgebra.expG Y := by
  apply Subtype.ext
  apply Units.ext
  rw [R.coe_coverCompactToUnits, R.coverCompactExp_eq_coverExp p hp, R.project_coverExp p hp,
    R.coe_toUnits_exp, IsExpLieAlgebra.coe_expG]
  exact congrArg NormedSpace.exp
    ((R.coe_compactLieAlgebraLinearEquiv ((eK).symm Y)).symm.trans (congrArg Subtype.val
      ((eK).apply_symm_apply Y)))

/-- Joint smoothness of the lifted compact exponential. -/
theorem contMDiff_coverCompactExp :
    letI := R.coverCompactChartedSpace p hp
    ContMDiff J J ∞ (R.coverCompactExp p) := by
  let := R.coverCompactChartedSpace p hp
  have he : R.coverCompactToUnits p ∘ R.coverCompactExp p =
      R.compactRange_expLieAlgebra.expG :=
    funext (R.coverCompactToUnits_coverCompactExp p hp)
  intro Y
  apply ((R.isLocalHomeomorph_coverCompactToUnits p hp).contMDiffAt_liftedChartedSpace_iff J J
    ((R.continuous_coverCompactExp p hp).continuousAt (x := Y))).mpr
  rw [he]
  exact R.compactRange_expLieAlgebra.contMDiff_expG.contMDiffAt

omit [IsTopologicalGroup E] in
private theorem extChartAt_coverCompact (k : K) :
    letI := R.coverCompactChartedSpace p hp
    (extChartAt J k : K → 𝔨) = (extChartAt J (R.coverCompactToUnits p k) :
      R.compactToUnits.range → 𝔨) ∘ R.coverCompactToUnits p := by
  let := R.coverCompactChartedSpace p hp
  funext x
  change (((R.isLocalHomeomorph_coverCompactToUnits p hp).localInverseAt k).symm.trans
    (chartAt 𝔨 (R.coverCompactToUnits p k))) x =
      chartAt 𝔨 (R.coverCompactToUnits p k) (R.coverCompactToUnits p x)
  simp only [OpenPartialHomeomorph.trans_apply, IsLocalHomeomorph.localInverseAt_symm]

omit [IsTopologicalGroup E] in
theorem extChartAt_coverCompact_self (k : K) :
    letI := R.coverCompactChartedSpace p hp
    extChartAt J k k = 0 := by
  let := R.coverCompactChartedSpace p hp
  rw [R.extChartAt_coverCompact p hp k]
  exact R.compactRange_expLieAlgebra.chart_self _

/-- Near zero the inverse chart at `k` is the lifted exponential translated
by `k`. -/
theorem eventuallyEq_extChartAt_symm_coverCompactExp (k : K) :
    letI := R.coverCompactChartedSpace p hp
    (extChartAt J k).symm =ᶠ[𝓝 (0 : 𝔨)] fun X => k * R.coverCompactExp p X := by
  let := R.coverCompactChartedSpace p hp
  let e := extChartAt J k
  let q := R.coverCompactToUnits p
  let b := extChartAt J (q k)
  have hs : Tendsto (fun X => k * R.coverCompactExp p X) (𝓝 (0 : 𝔨)) (𝓝 k) := by
    have hc : Continuous (fun X => k * R.coverCompactExp p X) :=
      continuous_const.mul (R.continuous_coverCompactExp p hp)
    simpa only [R.coverCompactExp_zero p hp, mul_one] using hc.tendsto (0 : 𝔨)
  have hb : (0 : 𝔨) ∈ b.target := by
    have hbk : b (q k) = 0 := R.compactRange_expLieAlgebra.chart_self (q k)
    rw [← hbk]
    exact b.map_source (mem_extChartAt_source (I := J) (q k))
  filter_upwards [hs ((isOpen_extChartAt_source (I := J) k).mem_nhds
    (mem_extChartAt_source (I := J) k)),
    (isOpen_extChartAt_target (I := J) (q k)).mem_nhds hb] with X hX hB
  have he : e (k * R.coverCompactExp p X) = X := by
    change extChartAt J k (k * R.coverCompactExp p X) = X
    rw [R.extChartAt_coverCompact p hp, comp_apply, map_mul, R.coverCompactToUnits_coverCompactExp p hp]
    exact b.right_inv hB
  exact (congrArg e.symm he.symm).trans (e.left_inv hX)

/-- Smoothness at a point can be checked in the translated lifted
exponential. -/
theorem contMDiffAt_iff_coverCompactExp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ∞ω} {f : K → V} (k : K) :
    letI := R.coverCompactChartedSpace p hp
    ContMDiffAt J 𝓘(ℝ, V) n f k ↔
      ContDiffAt ℝ n (fun Y : 𝔨 => f (k * R.coverCompactExp p Y)) 0 := by
  let := R.coverCompactChartedSpace p hp
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt,
    R.extChartAt_coverCompact_self p hp, modelWithCornersSelf_coe, range_id,
    contDiffWithinAt_univ]
  have he := (R.eventuallyEq_extChartAt_symm_coverCompactExp p hp k).fun_comp f
  exact ⟨fun h => h.congr_of_eventuallyEq he.symm, fun h => h.congr_of_eventuallyEq he⟩

end Langlands.RealReductive.RealReductiveGroup
