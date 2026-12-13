import Langlands.Representation.RealReductive.CompactDensityOrbit
import Langlands.Representation.RealReductive.KFiniteDistributionConvolution
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Compact translation spans of the distribution algebra -/

noncomputable section

open Function Set Langlands.LinearLieGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "K" => R.maximalCompact
local notation "T" => Module.End ℂ R.smoothTestFunctions
local notation "τ" => R.rightTranslateTest
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "gen" => (UniversalEnvelopingAlgebra.ι ℂ (L := R.complexLieAlgebra))

/-- Conjugating one enveloping operator by compact translations takes values
in a finite-dimensional subspace of the endomorphism algebra. -/
theorem exists_fg_enveloping_conjugates (u : U) :
    ∃ W : Submodule ℂ T, W.FG ∧ ∀ k : K, ∃ v ∈ W,
      τ k * R.envelopingTestAction u = v * τ k := by
  have hu : u ∈ Algebra.adjoin ℂ (range (gen : R.complexLieAlgebra → U)) := by
    rw [Langlands.Algebra.LieCasimir.enveloping_adjoin_range]
    trivial
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨X, rfl⟩ := hu
    let L := R.envelopingTestAction.toLinearMap.comp (gen).toLinearMap
    refine ⟨L.range, by exact Module.Finite.iff_fg.mp (Module.Finite.range L), fun k => ?_⟩
    exact ⟨_, ⟨R.complexAdjoint k X, rfl⟩, R.rightTranslateTest_mul_envelopingTestAction_ι k X⟩
  | algebraMap c =>
    let t := algebraMap ℂ T c
    refine ⟨Submodule.span ℂ {t}, Submodule.fg_span_singleton t, fun k => ?_⟩
    rw [AlgHom.commutes]
    exact ⟨t, Submodule.subset_span (mem_singleton _), (Algebra.commutes c (τ k)).symm⟩
  | add u v _ _ hu hv =>
    obtain ⟨W, hw, hW⟩ := hu
    obtain ⟨V, hv, hV⟩ := hv
    refine ⟨W ⊔ V, hw.sup hv, fun k => ?_⟩
    obtain ⟨a, ha, ea⟩ := hW k
    obtain ⟨b, hb, eb⟩ := hV k
    exact ⟨a + b, Submodule.add_mem_sup ha hb, by rw [map_add, mul_add, ea, eb, add_mul]⟩
  | mul u v _ _ hu hv =>
    obtain ⟨W, hw, hW⟩ := hu
    obtain ⟨V, hv, hV⟩ := hv
    refine ⟨W * V, hw.mul hv, fun k => ?_⟩
    obtain ⟨a, ha, ea⟩ := hW k
    obtain ⟨b, hb, eb⟩ := hV k
    exact ⟨a * b, Submodule.mul_mem_mul ha hb, by rw [map_mul, ← mul_assoc, ea,
      mul_assoc, eb, mul_assoc]⟩

theorem transport_rightTranslateTest_symm (σ : R.SmoothKAutomorphism) (k : K) :
    σ.transport (τ (σ.kRestrict.symm k)) = τ k := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  rw [SmoothKAutomorphism.transport_apply_apply, rightTranslateTest_apply, rightTranslateTest_apply]
  change (f : G → ℂ) (σ.toMulEquiv (σ.toMulEquiv.symm x * σ.toMulEquiv.symm k)) = _
  rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

private theorem fg_operator_of_le {W V : Submodule ℂ T} (hV : V.FG) (hle : W ≤ V) : W.FG := by
  exact Submodule.FG.of_le (R := ℂ) (M := T) hV hle

/-- The two compact translation spans are finite and all right translates
remain in the distribution algebra. -/
structure HasFiniteOperatorOrbits (a : T) : Prop where
  left : (R.leftOperatorOrbitSpan a).FG
  right : (R.rightOperatorOrbitSpan a).FG
  mem : ∀ k : K, a * τ k ∈ R.kFiniteDistributionAlgebra

theorem hasFiniteOperatorOrbits_generator (u : U) {h : G → ℂ} (hh : R.IsKFiniteDensity h) :
    R.HasFiniteOperatorOrbits (R.envelopingTestAction u * R.densityOperator h) := by
  obtain ⟨W, hW, hw⟩ := R.exists_fg_enveloping_conjugates u
  refine ⟨R.fg_operator_of_le (hW.mul (R.fg_leftOperatorOrbitSpan_densityOperator hh)) ?_,
    R.fg_operator_of_le ((R.fg_rightOperatorOrbitSpan_densityOperator hh).map
      (LinearMap.mulLeft ℂ (R.envelopingTestAction u))) ?_,
    R.enveloping_mul_densityOperator_mul_rightTranslateTest_mem u hh⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨v, hv, he⟩ := hw k
    dsimp only
    rw [← mul_assoc, he, mul_assoc]
    exact Submodule.mul_mem_mul hv (Submodule.subset_span ⟨k, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, (mul_assoc _ _ _).symm⟩

namespace HasFiniteOperatorOrbits

variable {R}

theorem transport {a : T} (ha : R.HasFiniteOperatorOrbits a) (σ : R.SmoothKAutomorphism) :
    R.HasFiniteOperatorOrbits (σ.transport a) := by
  refine ⟨R.fg_operator_of_le (ha.left.map σ.transport.toLinearMap) ?_,
    R.fg_operator_of_le (ha.right.map σ.transport.toLinearMap) ?_, fun k => ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨σ.kRestrict.symm k, rfl⟩, ?_⟩
    exact (map_mul σ.transport _ _).trans (by rw [R.transport_rightTranslateTest_symm])
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨σ.kRestrict.symm k, rfl⟩, ?_⟩
    exact (map_mul σ.transport _ _).trans (by rw [R.transport_rightTranslateTest_symm])
  · rw [← R.transport_rightTranslateTest_symm σ k, ← map_mul]
    exact R.transport_mem_kFiniteDistributionAlgebra σ (ha.mem _)

theorem zero : R.HasFiniteOperatorOrbits 0 := by
  refine ⟨R.fg_operator_of_le Submodule.fg_bot ?_, R.fg_operator_of_le Submodule.fg_bot ?_,
    fun k => by rw [zero_mul]; exact zero_mem _⟩
  · simp [leftOperatorOrbitSpan]
  · simp [rightOperatorOrbitSpan]

theorem add {a b : T} (ha : R.HasFiniteOperatorOrbits a) (hb : R.HasFiniteOperatorOrbits b) :
    R.HasFiniteOperatorOrbits (a + b) := by
  refine ⟨R.fg_operator_of_le (ha.left.sup hb.left) ?_,
    R.fg_operator_of_le (ha.right.sup hb.right) ?_, fun k => ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [mul_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [add_mul]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
  · rw [add_mul]
    exact add_mem (ha.mem k) (hb.mem k)

theorem smul {a : T} (ha : R.HasFiniteOperatorOrbits a) (c : ℂ) :
    R.HasFiniteOperatorOrbits (c • a) := by
  refine ⟨R.fg_operator_of_le ha.left ?_, R.fg_operator_of_le ha.right ?_, fun k => ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [smul_mul_assoc]
    exact R.kFiniteDistributionAlgebra.smul_mem c (ha.mem k)

theorem mul {a b : T} (ha : R.HasFiniteOperatorOrbits a) (hb : R.HasFiniteOperatorOrbits b)
    (ha' : a ∈ R.kFiniteDistributionAlgebra) : R.HasFiniteOperatorOrbits (a * b) := by
  refine ⟨R.fg_operator_of_le (ha.left.map (LinearMap.mulRight ℂ b)) ?_,
    R.fg_operator_of_le (hb.right.map (LinearMap.mulLeft ℂ a)) ?_, fun k => ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, mul_assoc _ _ _⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, (mul_assoc _ _ _).symm⟩
  · rw [mul_assoc]
    exact mul_mem ha' (hb.mem k)

end HasFiniteOperatorOrbits

theorem hasFiniteOperatorOrbits_of_mem {a : T} (ha : a ∈ R.kFiniteDistributionAlgebra) :
    R.HasFiniteOperatorOrbits a := by
  induction ha using NonUnitalAlgebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨σ, u, h, hh, rfl⟩ := ha
    exact (R.hasFiniteOperatorOrbits_generator u hh).transport σ
  | zero => exact HasFiniteOperatorOrbits.zero
  | add a b _ _ ha hb => exact ha.add hb
  | smul c a _ ha => exact ha.smul c
  | mul a b ha' _ ha hb => exact ha.mul hb ha'

theorem mem_rightOperatorOrbitSpan (a : T) : a ∈ R.rightOperatorOrbitSpan a := by
  apply Submodule.subset_span
  refine ⟨1, LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)⟩
  have h : τ ((1 : K) : G) f = f := Subtype.ext (funext fun g => by simp)
  rw [Module.End.mul_apply, h]

theorem mul_mem_rightOperatorOrbitSpan {a b : T} (hb : b ∈ R.rightOperatorOrbitSpan a) (k : K) :
    b * τ k ∈ R.rightOperatorOrbitSpan a := by
  suffices h : R.rightOperatorOrbitSpan a ≤
      (R.rightOperatorOrbitSpan a).comap (LinearMap.mulRight ℂ (τ k)) from h hb
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, rfl⟩
  change a * τ l * τ k ∈ R.rightOperatorOrbitSpan a
  rw [mul_assoc]
  have he : τ l * τ k = τ ((l * k : K) : G) := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    simp [Module.End.mul_apply, mul_assoc]
  rw [he]
  exact Submodule.subset_span ⟨l * k, rfl⟩

theorem mem_distribution_of_mem_rightOperatorOrbitSpan {a b : T}
    (ha : a ∈ R.kFiniteDistributionAlgebra) (hb : b ∈ R.rightOperatorOrbitSpan a) :
    b ∈ R.kFiniteDistributionAlgebra := by
  suffices h : R.rightOperatorOrbitSpan a ≤ R.kFiniteDistributionAlgebra.toSubmodule from h hb
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  exact (R.hasFiniteOperatorOrbits_of_mem ha).mem k

end Langlands.RealReductive.RealReductiveGroup
