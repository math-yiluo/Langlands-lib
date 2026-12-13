import Langlands.Algebra.HarishChandra.RegularReflectionOrbit
import Langlands.Representation.RealReductive.CompactCartanCorootEvaluation
import Langlands.Representation.RealReductive.CompactCartanSliceData

/-! # The Weyl orbit of a regular compact Cartan parameter -/

noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "𝔤ₘ" => ComplexGroupLieAlgebra I G
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "eH" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔱) e𝔤

open private lie_eq_complexCartanForm from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
open private rootPairing_self_pos from
  Langlands.Representation.RealReductive.CompactCartanRhoDominance

private theorem mem_sliceWeightSpace {α : 𝔱 →ₗ[ℝ] ℂ} {Y : R.complexLieAlgebra}
    (hY : Y ∈ R.cartanRootSpace 𝔱 α) :
    e𝔤 Y ∈ LieModule.weightSpace 𝔤ₘ ⇑(R.cartanSliceForm 𝔱 α) := by
  rw [LieModule.mem_weightSpace]
  intro x
  obtain ⟨y, rfl⟩ := (eH).surjective x
  change ⁅e𝔤 (y : R.complexLieAlgebra), e𝔤 Y⁆ = R.cartanSliceForm 𝔱 α (eH y) • e𝔤 Y
  rw [← LieEquiv.map_lie, ← map_smul, R.cartanSliceForm_apply_transport,
    lie_eq_complexCartanForm R hY]

/-- Extension of Cartan forms to the complex Cartan slice as a linear equivalence. -/
private def extendOrbitForm (𝔱 : LieSubalgebra ℝ R.lieAlgebra) :
    (𝔱 →ₗ[ℝ] ℂ) ≃ₗ[ℂ] (R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ) :=
  (LinearMap.liftBaseChangeEquiv ℂ).trans
    ((R.cartanSliceEquiv 𝔱).toLinearEquiv.arrowCongr (LinearEquiv.refl ℂ ℂ))

private theorem exists_root_of_reflectionRoot (i : ReflectionRoot H) :
    ∃ α, R.IsRoot 𝔱 α ∧ i.root = R.cartanSliceForm 𝔱 α := by
  let E := R.extendOrbitForm 𝔱
  obtain ⟨α,hα⟩ := E.surjective i.root
  have hw : i.root = R.cartanSliceForm 𝔱 α := hα.symm
  refine ⟨α, ⟨E.map_ne_zero_iff.mp (by rw [hα]; exact i.root_ne_zero), ?_⟩, hw⟩
  have hn : ∃ v ∈ LieModule.weightSpace 𝔤ₘ ⇑i.root, v ≠ 0 := by
    simpa [LieSubmodule.eq_bot_iff] using i.weightSpace_ne_bot
  obtain ⟨v,hv,hv₀⟩ := hn
  refine (R.rootSpace 𝔱 α).ne_bot_iff.mpr ⟨(e𝔤).symm v, ?_,
    (e𝔤).symm.toLinearEquiv.map_ne_zero_iff.mpr hv₀⟩
  rw [hw, LieModule.mem_weightSpace] at hv
  rw [R.mem_rootSpace]
  intro X
  apply (e𝔤).injective
  change e𝔤 ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra), (e𝔤).symm v⁆ = e𝔤 (α X • (e𝔤).symm v)
  rw [LieEquiv.map_lie, map_smul, LieEquiv.apply_symm_apply]
  have he := hv (eH (R.complexCartanOne X))
  rw [R.cartanSliceForm_apply_transport, R.complexCartanForm_one] at he
  exact he

private theorem reflectionRoot_coroot (h𝔱 : R.IsCompactCartan 𝔱) (i : ReflectionRoot H)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔱 α) (hi : i.root = R.cartanSliceForm 𝔱 α) :
    i.coroot = (2 / α (R.corootVector 𝔱 α)) • eH (R.complexCartanOne (R.corootVector 𝔱 α)) := by
  let Y := R.corootVector 𝔱 α
  let c := (2 : ℂ) / α Y
  let h := c • eH (R.complexCartanOne Y)
  have hpos : 0 < (α Y).im := rootPairing_self_pos R h𝔱 hα
  have hne : α Y ≠ 0 := fun he => hpos.ne' (by simp [he])
  have ht : i.root h = 2 := by
    dsimp only [h]
    rw [hi, map_smul, R.cartanSliceForm_apply_transport, R.complexCartanForm_one, smul_eq_mul]
    exact div_mul_cancel₀ _ hne
  obtain ⟨e,he,f,hf,hef⟩ := R.exists_bracket_eq_corootVector h𝔱 hα
  have hj : ∃ u v : 𝔤ₘ, u ∈ LieModule.weightSpace 𝔤ₘ ⇑i.root ∧ v ∈ LieModule.weightSpace 𝔤ₘ (-⇑i.root) ∧
      ⁅u, v⁆ = (h : 𝔤ₘ) := by
    rw [hi]
    refine ⟨e𝔤 e, c • e𝔤 f, R.mem_sliceWeightSpace he, ?_, ?_⟩
    · refine (LieModule.weightSpace 𝔤ₘ (-⇑(R.cartanSliceForm 𝔱 α))).smul_mem c ?_
      have heq : ⇑(R.cartanSliceForm 𝔱 (-α)) = -⇑(R.cartanSliceForm 𝔱 α) := by
        funext x
        exact LinearMap.congr_fun (map_neg (R.extendOrbitForm 𝔱) α) x
      rw [← heq]
      exact R.mem_sliceWeightSpace hf
    · rw [lie_smul (R := ℂ) c (e𝔤 e) (e𝔤 f), ← LieEquiv.map_lie, hef]
      rfl
  let j : ReflectionRoot H := ⟨i.root, h, ht, hj⟩
  have heq : i = j := ReflectionRoot.root_injective
    (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1) rfl
  exact congrArg ReflectionRoot.coroot heq

/-- The orbit map on the complex Weyl group is injective at the slice form
of a regular compact Cartan parameter. -/
theorem injective_cartanSliceForm_orbit (h𝔱 : R.IsCompactCartan 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hreg : R.IsRegularParameter 𝔱 lam) :
    Function.Injective fun s : rootReflectionGroup H => s.val (R.cartanSliceForm 𝔱 lam) := by
  apply ReflectionRoot.orbit_injective (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1)
  intro i
  obtain ⟨α, hα, hi⟩ := R.exists_root_of_reflectionRoot i
  rw [R.reflectionRoot_coroot h𝔱 i hα hi, map_smul, R.cartanSliceForm_apply_transport,
    R.complexCartanForm_one, smul_eq_mul, ← R.compactCartanCorootEvaluation_eq_re_normalized h𝔱 hα,
    R.compactCartanCorootEvaluation_apply]
  exact mul_ne_zero (div_ne_zero two_ne_zero (rootPairing_self_pos R h𝔱 hα).ne') (hreg α hα)

/-- The embedding indexing the distinct Weyl translates of a regular parameter. -/
def regularCartanOrbitEmbedding (h𝔱 : R.IsCompactCartan 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hreg : R.IsRegularParameter 𝔱 lam) :
    rootReflectionGroup H ↪ (H →ₗ[ℂ] ℂ) :=
  ⟨_, R.injective_cartanSliceForm_orbit h𝔱 hreg⟩

end Langlands.RealReductive.RealReductiveGroup
