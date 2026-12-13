import Langlands.Representation.RealReductive.CartanCentralizerDescentStatement
import Langlands.Representation.RealReductive.CartanSubgroupExponential
import Langlands.Representation.RealReductive.CartanSubgroupProof
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleElementCentralizer

/-! # Normality and the polar factors of a Cartan centralizer -/

noncomputable section

set_option autoImplicit false

open Filter Topology Set Module Langlands.LinearLieGroup
open Langlands.HarmonicAnalysis.UnitConjugation

namespace Langlands.RealReductive.RealReductiveGroup

open private logGram_mem_cartan from Langlands.Representation.RealReductive.CartanSubgroupPolar
open private cartanVector cartanVector_val cartanKFactor from
  Langlands.Representation.RealReductive.CartanDecompositionProof

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra} {s : R.zeroGroup}

theorem normal_of_mem_cartan (hh : R.IsThetaStableCartan h) (hs : s ∈ R.cartanSubgroup h) :
    Commute (R.zeroGroupToUnits s : A) (R.dagger (R.zeroGroupToUnits s : A)) := by
  let u := R.toUnits (s : G)
  have hc : Commute (u : A) (R.logGram (s : G)) :=
    (R.adjoint_eq_self_iff_commute _ _).mp
      (R.mem_cartanSubgroup.mp hs _ (logGram_mem_cartan R hh ⟨s,hs⟩))
  have hd := hc.exp_right
  rw [R.exp_logGram] at hd
  change (u : A) * R.dagger (u : A) = R.dagger (u : A) * (u : A)
  apply u.isUnit.mul_right_cancel
  rw [mul_assoc (u : A) (R.dagger (u : A))]
  exact hd.eq

theorem commute_dagger_of_normal {a x : A} (ha : Commute a (R.dagger a))
    (hx : Commute a x) : Commute a (R.dagger x) := by
  let z := R.dagger a * x - x * R.dagger a
  have hz : Commute a z := (ha.mul_right hx).sub_right (hx.mul_right ha)
  have hzero : z = 0 := by
    by_contra hn
    have hp := involutionTraceForm_self_pos R.dagger_isPositive hn
    change 0 < involutionTraceForm R.dagger (R.dagger a * x - x * R.dagger a) z at hp
    rw [map_sub (involutionTraceForm R.dagger), LinearMap.sub_apply, involutionTraceForm_mul_left, involutionTraceForm_mul_right,
      R.dagger.apply_apply, hz.eq, sub_self] at hp
    exact (lt_irrefl _ hp)
  have he := congrArg R.dagger (sub_eq_zero.mp hzero)
  simp only [R.dagger.apply_mul, R.dagger.apply_apply] at he
  exact he.symm

theorem isSemisimple_lmul_of_normal {a : A} (ha : Commute a (R.dagger a)) :
    (Algebra.lmul ℝ A a).IsSemisimple := by
  obtain ⟨b,hb,hss,hn,hc⟩ := exists_semisimple_part (F := ℝ) a
  have he : a - b = 0 := by
    by_contra hne
    have h1 := R.commute_dagger_of_normal ha ((Commute.refl a).sub_right hc.symm)
    have h2 := Algebra.commute_of_mem_adjoin_singleton_of_commute hb h1.symm
    have hd := h1.symm.sub_right h2
    have ht := LinearMap.isNilpotent_trace_of_isNilpotent
      ((LinearMap.isNilpotent_mulLeft_iff ℝ _).mpr (hd.isNilpotent_mul_left hn))
    exact (R.dagger_isPositive _ hne).ne' (isNilpotent_iff_eq_zero.mp ht)
  rwa [sub_eq_zero.mp he]

theorem descent_commute {l : R.zeroGroup} (hl : l ∈ R.cartanDescentGroup s) : Commute s l := by
  obtain ⟨z,_,rfl⟩ := hl
  exact (Subgroup.mem_centralizer_singleton_iff.mp z.property).symm

theorem isClosed_cartanDescentGroup (s : R.zeroGroup) :
    IsClosed (R.cartanDescentGroup s : Set R.zeroGroup) := by
  let : T2Space R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.isEmbedding.t2Space
  let C := Subgroup.centralizer ({s} : Set R.zeroGroup)
  have hC : IsClosed (C : Set R.zeroGroup) := Set.isClosed_centralizer _
  exact hC.isClosedMap_subtype_val _ (isClosed_connectedComponent (x := (1 : C)))

theorem mem_descent_of_path (γ : ℝ → R.zeroGroup) (hc : Continuous γ) (h0 : γ 0 = 1)
    (hs : ∀ t, Commute s (γ t)) (t : ℝ) : γ t ∈ R.cartanDescentGroup s := by
  let C := Subgroup.centralizer ({s} : Set R.zeroGroup)
  let f : ℝ → C := fun r => ⟨γ r, Subgroup.mem_centralizer_singleton_iff.mpr (hs r).eq.symm⟩
  have hf : Continuous f := hc.subtype_mk _
  have hf0 : f 0 = 1 := Subtype.ext h0
  exact ⟨f t, (isPreconnected_range hf).subset_connectedComponent ⟨0,hf0⟩ ⟨t,rfl⟩, rfl⟩

/-- Modulo its identity component the centralizer is represented by compact elements. -/
theorem polar_descent (ha : Commute (R.zeroGroupToUnits s : A) (R.dagger (R.zeroGroupToUnits s : A)))
    {z : R.zeroGroup} (hz : Commute s z) :
    ∃ k : R.zeroGroup, (k : G) ∈ R.maximalCompact ∧ z * k⁻¹ ∈ R.cartanDescentGroup s := by
  let g := ((z⁻¹ : R.zeroGroup) : G)
  let a := (R.toUnits (s : G) : A)
  have hc : Commute a (R.toUnits g : A) := by
    have he := congrArg (fun w : R.zeroGroup => (R.zeroGroupToUnits w : A)) hz.inv_right.eq
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul] at he
    exact he
  have hw : Commute a ((cartanVector R g : R.lieAlgebra) : A) := by
    rw [cartanVector_val R]
    exact (ParabolicPair.commute_logGram ((R.commute_dagger_of_normal ha hc).mul_right hc)).smul_right _
  let X := (cartanVector R g : R.lieAlgebra)
  let k : R.zeroGroup := ⟨cartanKFactor R g, R.maximalCompact_le_zeroGroup (cartanKFactor R g).property⟩
  have hk : (k : G) = g * (R.exp X)⁻¹ := rfl
  have hx : X ∈ R.lieZeroGroup := by
    rw [R.mem_lieZeroGroup_iff_exp]
    have h : R.exp X = (k : G)⁻¹ * g := by rw [hk]; group
    rw [h]
    exact R.zeroGroup.mul_mem (R.zeroGroup.inv_mem k.2) (z⁻¹ : R.zeroGroup).2
  let γ := fun t : ℝ => (⟨R.exp (t • X), hx t⟩ : R.zeroGroup)
  have hγ : Continuous γ := (R.continuous_exp.comp (continuous_id.smul continuous_const)).subtype_mk _
  have hcγ (t : ℝ) : Commute s (γ t) := by
    apply Subtype.ext
    apply R.toUnits_injective
    apply Units.ext
    change (R.toUnits ((s : G) * R.exp (t • X)) : A) = (R.toUnits (R.exp (t • X) * (s : G)) : A)
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, R.coe_toUnits_exp]
    exact (hw.smul_right t).exp_right.eq
  have hm := R.mem_descent_of_path γ hγ (Subtype.ext (by simp [γ])) hcγ 1
  refine ⟨k⁻¹, R.maximalCompact.inv_mem (cartanKFactor R g).property, ?_⟩
  have he : z * (k⁻¹)⁻¹ = (γ 1)⁻¹ := by
    rw [inv_inv]
    apply Subtype.ext
    change (z : G) * (k : G) = (R.exp ((1 : ℝ) • X))⁻¹
    rw [hk, one_smul]
    change (z : G) * ((z : G)⁻¹ * _) = _
    group
  rw [he]
  exact (R.cartanDescentGroup s).inv_mem hm

end Langlands.RealReductive.RealReductiveGroup
