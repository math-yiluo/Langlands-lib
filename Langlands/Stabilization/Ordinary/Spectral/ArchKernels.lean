import Langlands.Stabilization.Ordinary.Spectral.PureLevelKernel
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions

/-! # Smooth kernels with finite right compact types -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 90000

open Langlands.RealReductive Langlands.LinearLieGroup Langlands.FiniteVectors
open MeasureTheory Set Filter
open scoped Classical CompactlySupported Manifold ContDiff Pointwise Topology

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank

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

/-- Only right compact types are constrained in the middle of a convolution. -/
def rightSpace : Submodule ℂ (G → ℂ) where
  carrier := {f | f ∈ R.smoothTestFunctions ∧ ∃ W : Submodule ℂ (G → ℂ), W.FG ∧
    ∀ k : K, (fun x => f (x * k.val)) ∈ W}
  zero_mem' := ⟨zero_mem _, ⊥, Submodule.fg_bot, fun _ => zero_mem _⟩
  add_mem' := by
    rintro f g ⟨hf, U, hu, h⟩ ⟨hg, V, hv, h'⟩
    exact ⟨add_mem hf hg, U ⊔ V, hu.sup hv, fun k => Submodule.add_mem_sup (h k) (h' k)⟩
  smul_mem' := by
    rintro c f ⟨hf, U, hu, h⟩
    exact ⟨Submodule.smul_mem _ c hf, U, hu, fun k => U.smul_mem c (h k)⟩

def arch : rightSpace R →ₗ[ℂ] C_c(G, ℂ) where
  toFun f := ⟨⟨f.val, f.property.1.1.continuous⟩, f.property.1.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem generator (f : G → ℂ) (h : f ∈ rightSpace R) :
    arch R ⟨f,h⟩ ∈ Submodule.span ℂ (range (arch R)) :=
  Submodule.subset_span ⟨_, rfl⟩

theorem arch_translated : KernelAlgebra.Translated (arch R) := by
  intro x f
  obtain ⟨hf, W, hw, h⟩ := f.property
  let t := Homeomorph.mulLeft x⁻¹
  have hm : f.val ∘ t ∈ rightSpace R := by
    refine ⟨R.comp_mem_smoothTestFunctions hf t (contMDiff_const.mul contMDiff_id),
      W.map (LinearMap.funLeft ℂ ℂ t), hw.map _, fun k => ⟨_,h k,?_⟩⟩
    funext y
    change f.val (x⁻¹ * y * k.val) = f.val (x⁻¹ * (y * k.val))
    rw [mul_assoc]
  refine ⟨_, generator R _ hm, fun y => ?_⟩
  change f.val (x⁻¹ * (x * y)) = f.val y
  rw [inv_mul_cancel_left]

theorem arch_finite (f : rightSpace R) :
    IsFiniteVector (left K) (UnitaryOrbit.involution (arch R f) : G → ℂ) := by
  obtain ⟨W, hw, h⟩ := f.property.2
  let J := LinearMap.funLeft ℂ ℂ (Inv.inv : G → G)
  let S := (starLinearEquiv ℂ (A := G → ℂ)).toLinearMap
  let V := (W.map J).map S
  have : FiniteDimensional ℂ V := Module.Finite.iff_fg.mpr ((hw.map J).map S)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k,rfl⟩
  refine ⟨_, ⟨_,h k,rfl⟩, ?_⟩
  funext y
  change star (f.val (y⁻¹ * k.val)) = star (f.val ((k.val⁻¹ * y)⁻¹))
  rw [mul_inv_rev, inv_inv]

private theorem cutoff {s : Set G} (hs : IsCompact s) :
    ∃ u : G → ℂ, u ∈ R.smoothTestFunctions ∧ (∀ x ∈ s, u x = 1) ∧
      ∀ (x : G) (k : K), u (x * k.val) = u x := by
  have : T2Space G := R.isEmbedding.t2Space
  have : SecondCountableTopology G := R.secondCountableTopology
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  have hc := hs.mul R.isMaximalCompact.1
  obtain ⟨t,ht,hst⟩ := exists_compact_superset hc
  obtain ⟨χ,h1,h0,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    hc.isClosed hst
  let f : R.smoothTestFunctions :=
    ⟨fun x => χ x, Complex.ofRealCLM.contDiff.contMDiff.comp χ.contMDiff,
      (HasCompactSupport.intro ht h0).comp_left Complex.ofReal_zero⟩
  let u := R.kAverage 1 f
  have he (x : G) : u.val x = ∫ k : K, f.val (x * k.val) ∂R.maximalCompactHaar := by
    simp only [u, R.kAverage_apply, ContinuousMap.one_apply, one_mul]
  refine ⟨u.val,u.property,fun x hx => ?_,fun x k => ?_⟩
  · obtain ⟨U,_,hU,hχ⟩ := mem_nhdsSet_iff_exists.mp h1
    have hf (k : K) : f.val (x * k.val) = 1 := by
      have he' : χ (x * k.val) = 1 := hχ (hU (Set.mul_mem_mul hx k.property))
      change (χ (x * k.val) : ℂ) = 1
      rw [he', Complex.ofReal_one]
    simp [he, hf]
  · rw [he, he, ← integral_mul_left_eq_self (fun l : K => f.val (x * l.val)) k]
    simp only [Subgroup.coe_mul, mul_assoc]

private theorem weighted (u : G → ℂ) (hu : u ∈ R.smoothTestFunctions)
    (hi : ∀ (x : G) (k : K), u (x * k.val) = u x) (l : A →ₗ[ℝ] ℂ) :
    (fun x => u x * l (R.toUnits x).val) ∈ rightSpace R := by
  have hd := l.toContinuousLinearMap.contDiff.contMDiff.comp (Bridge.contMDiff_coe_toUnits R)
  let T : (A →ₗ[ℝ] ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun d x => u x * d (R.toUnits x).val
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun c d => funext fun x => mul_left_comm (u x) c (d (R.toUnits x).val) }
  let : Module.Finite ℂ (A →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  refine ⟨⟨contDiff_mul.comp_contMDiff (hu.1.prodMk_space hd), hu.2.mul_right⟩,
    T.range, Submodule.fg_range T, fun k => ?_⟩
  refine ⟨l.comp (LinearMap.mulRight ℝ (R.toUnits k.val).val), ?_⟩
  funext x
  change u x * l ((R.toUnits x).val * (R.toUnits k.val).val) =
    u (x * k.val) * l (R.toUnits (x * k.val)).val
  rw [hi x k, map_mul R.toUnits, Units.val_mul]

theorem arch_algebra : KernelAlgebra (arch R) where
  at_one := by
    obtain ⟨u,hu,he,hi⟩ := cutoff R (isCompact_singleton (x := (1 : G)))
    have h : u ∈ rightSpace R := by
      refine ⟨hu, Submodule.span ℂ {u}, Submodule.fg_span_singleton _, fun k => ?_⟩
      rw [show (fun x => u (x * k.val)) = u from funext (fun x => hi x k)]
      exact Submodule.subset_span (mem_singleton _)
    refine ⟨_, generator R _ h, show u 1 ≠ 0 from ?_⟩
    rw [he _ (mem_singleton _)]
    exact one_ne_zero
  separate x y hxy := by
    obtain ⟨u,hu,he,hi⟩ := cutoff R ((isCompact_singleton (x := y)).insert x)
    have h : (R.toUnits x).val - (R.toUnits y).val ≠ 0 :=
      sub_ne_zero.mpr fun e => hxy (R.isEmbedding.injective (Units.ext e))
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℝ h
    let d := Complex.ofRealCLM.toLinearMap.comp l
    refine ⟨_, generator R _ (weighted R u hu hi d), ?_⟩
    change u x * (l (R.toUnits x).val : ℂ) ≠ u y * (l (R.toUnits y).val : ℂ)
    rw [he x (by simp), he y (by simp), one_mul, one_mul]
    exact fun e => hl (by rw [map_sub, Complex.ofReal_injective e, sub_self])
  mul f hf g hg := by
    have hr : Submodule.span ℂ (range (arch R)) ≤ (arch R).range :=
      Submodule.span_le.mpr fun _ h => h
    obtain ⟨a,rfl⟩ := hr hf
    obtain ⟨b,rfl⟩ := hr hg
    obtain ⟨ha,U,hu,h⟩ := a.property
    obtain ⟨hb,V,hv,h'⟩ := b.property
    exact generator R (fun x => a.val x * b.val x)
      ⟨⟨contDiff_mul.comp_contMDiff (ha.1.prodMk_space hb.1),ha.2.mul_right⟩, U * V, hu.mul hv, fun k =>
        Submodule.mul_mem_mul (h k) (h' k)⟩
  conj f hf := by
    have hr : Submodule.span ℂ (range (arch R)) ≤ (arch R).range :=
      Submodule.span_le.mpr fun _ h => h
    obtain ⟨a,rfl⟩ := hr hf
    obtain ⟨ha,U,hu,h⟩ := a.property
    let S := (starLinearEquiv ℂ (A := G → ℂ)).toLinearMap
    exact generator R (fun x => star (a.val x))
      ⟨⟨Complex.conjCLE.contDiff.contMDiff.comp ha.1,ha.2.comp_left (star_zero ℂ)⟩,
        U.map S, hu.map S, fun k => ⟨_, h k, rfl⟩⟩

end Langlands.Stabilization.Ordinary.Spectral.KernelRank
