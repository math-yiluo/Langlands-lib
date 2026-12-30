import Langlands.Stabilization.Ordinary.Spectral.OuterDetection

/-! Two-sided compact-finite smooth kernels separating archimedean points. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 130000

open Langlands.RealReductive Langlands.LinearLieGroup Langlands.FiniteVectors
open MeasureTheory Set
open scoped Classical CompactlySupported Manifold ContDiff Pointwise Topology

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

open private cutoff weighted from Langlands.Stabilization.Ordinary.Spectral.ArchKernels

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "K" => R.maximalCompact

/-- A smooth bi-invariant cutoff taking value one at a given point. -/
theorem bi_cutoff (x : G) : ∃ u ∈ R.smoothTestFunctions, u x = 1 ∧
    (∀ (g : G) (k : K), u (g * k.val) = u g) ∧ (∀ (g : G) (k : K), u (k.val⁻¹ * g) = u g) := by
  obtain ⟨f,hf,he,hr⟩ := cutoff R (R.isMaximalCompact.1.mul (isCompact_singleton (x := x⁻¹)))
  let h : R.smoothTestFunctions := ⟨f ∘ Inv.inv,
    R.comp_mem_smoothTestFunctions hf (Homeomorph.inv G) (contMDiff_inv I ∞)⟩
  let u := R.kAverage 1 h
  have ev (g : G) : u.val g = ∫ k : K, f ((g * k.val)⁻¹) ∂R.maximalCompactHaar := by
    simp only [u, R.kAverage_apply, ContinuousMap.one_apply, one_mul]; rfl
  refine ⟨u.val,u.property,?_,fun g k => ?_,fun g k => ?_⟩
  · have one (k : K) : f ((x * k.val)⁻¹) = 1 := by
      rw [mul_inv_rev]
      exact he _ (Set.mul_mem_mul ((K).inv_mem k.property) (mem_singleton _))
    simp only [ev, one]
    simp
  · rw [ev, ev, ← integral_mul_left_eq_self (fun l : K => f ((g * l.val)⁻¹)) k]
    simp only [Subgroup.coe_mul, mul_assoc]
  · rw [ev, ev]
    refine integral_congr_ae (ae_of_all _ fun l => ?_)
    simp only [mul_inv_rev, inv_inv, ← mul_assoc, hr _ k]

abbrev ArchIndex := {i : rightSpace R // IsFiniteVector (left K) i.val}

def archOuter (i : ArchIndex R) : C_c(G, ℂ) := arch R i.val

private theorem isolate (x y : G) :
    ∃ i, archOuter R i x ≠ 0 ∧ (x ≠ y → archOuter R i y = 0) := by
  obtain ⟨u,hu,hx,hr,hl⟩ := bi_cutoff R x
  have hu' : u ∈ rightSpace R := by
    refine ⟨hu,Submodule.span ℂ {u},Submodule.fg_span_singleton _,fun k => ?_⟩
    rw [show (fun g => u (g * k.val)) = u from funext (fun g => hr g k)]
    exact Submodule.subset_span (mem_singleton _)
  have hfu : IsFiniteVector (left K) u := by
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {u})
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change left K k u ∈ Submodule.span ℂ {u}
    rw [show left K k u = u from funext fun g => hl g k]
    exact Submodule.subset_span (mem_singleton _)
  by_cases h : x = y
  · exact ⟨⟨⟨u,hu'⟩,hfu⟩, show u x ≠ 0 by rw [hx]; exact one_ne_zero, fun ne => (ne h).elim⟩
  have hxy : (R.toUnits x).val - (R.toUnits y).val ≠ 0 :=
    sub_ne_zero.mpr fun e => h (R.isEmbedding.injective (Units.ext e))
  obtain ⟨l,hn⟩ := Module.Projective.exists_dual_ne_zero ℝ hxy
  let d := Complex.ofRealCLM.toLinearMap.comp l
  let T : (A →ₗ[ℝ] ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun a g => u g * a (R.toUnits g).val
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun c a => funext fun g => mul_left_comm (u g) c (a (R.toUnits g).val) }
  let : Module.Finite ℂ (A →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hf : IsFiniteVector (left K) (T d) := by
    apply Submodule.finiteDimensional_of_le (S₂ := T.range)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine ⟨d.comp (LinearMap.mulLeft ℝ (R.toUnits k.val⁻¹).val),funext fun g => ?_⟩
    change u g * d ((R.toUnits k.val⁻¹).val * (R.toUnits g).val) =
      u (k.val⁻¹ * g) * d (R.toUnits (k.val⁻¹ * g)).val
    rw [hl g k,map_mul R.toUnits,Units.val_mul]
  let c := -d (R.toUnits y).val
  let j : rightSpace R := ⟨T d + c • u,add_mem (weighted R u hu hr d) (Submodule.smul_mem _ c hu')⟩
  refine ⟨⟨j,hf.add (hfu.smul c)⟩,?_,fun _ => ?_⟩
  · change u x * d (R.toUnits x).val + (-d (R.toUnits y).val) * u x ≠ 0
    rw [hx, one_mul, mul_one, ← sub_eq_add_neg, ← map_sub]
    exact fun e => hn (Complex.ofReal_eq_zero.mp e)
  · change u y * d (R.toUnits y).val + (-d (R.toUnits y).val) * u y = 0
    ring

private theorem finite_mul {f g : G → ℂ} (hf : IsFiniteVector (left K) f)
    (hg : IsFiniteVector (left K) g) : IsFiniteVector (left K) (f * g) := by
  let U := orbitSpan (left K) f
  let V := orbitSpan (left K) g
  have hu : U.FG := Module.Finite.iff_fg.mp hf
  have hv : V.FG := Module.Finite.iff_fg.mp hg
  have : FiniteDimensional ℂ (U * V : Submodule ℂ (G → ℂ)) := Module.Finite.iff_fg.mpr (hu.mul hv)
  apply Submodule.finiteDimensional_of_le (S₂ := U * V)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact Submodule.mul_mem_mul (action_mem_orbitSpan (left K) k f) (action_mem_orbitSpan (left K) k g)

private theorem finite_conj {f : G → ℂ} (hf : IsFiniteVector (left K) f) :
    IsFiniteVector (left K) (star f) := by
  let T := (starLinearEquiv ℂ (A := G → ℂ)).toLinearMap
  let U := orbitSpan (left K) f
  have hu : U.FG := Module.Finite.iff_fg.mp hf
  have : FiniteDimensional ℂ (U.map T) := Module.Finite.iff_fg.mpr (hu.map T)
  apply Submodule.finiteDimensional_of_le (S₂ := U.map T)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact ⟨_,action_mem_orbitSpan (left K) k f,rfl⟩

theorem arch_outer : OuterFamily (archOuter R) where
  isolate := isolate R
  mul i j := by
    have h := (arch_algebra R).mul _ (Submodule.subset_span (mem_range_self i.val))
      _ (Submodule.subset_span (mem_range_self j.val))
    have hr : Submodule.span ℂ (range (arch R)) ≤ (arch R).range := Submodule.span_le.mpr fun _ h => h
    obtain ⟨a,ha⟩ := hr h
    have he : a.val = i.val.val * j.val.val := funext fun g => DFunLike.congr_fun ha g
    exact ⟨⟨a,he.symm ▸ finite_mul R i.property j.property⟩,fun g => congrFun he g⟩
  conj i := by
    have h := (arch_algebra R).conj _ (Submodule.subset_span (mem_range_self i.val))
    have hr : Submodule.span ℂ (range (arch R)) ≤ (arch R).range := Submodule.span_le.mpr fun _ h => h
    obtain ⟨a,ha⟩ := hr h
    have he : a.val = star i.val.val := funext fun g => DFunLike.congr_fun ha g
    exact ⟨⟨a,he.symm ▸ finite_conj R i.property⟩,fun g => congrFun he g⟩

end Langlands.Stabilization.Ordinary.Spectral.KernelRank
