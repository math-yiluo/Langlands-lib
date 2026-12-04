import Langlands.Shimura.Unitary.HarrisUnitaryRealQuotientDifferential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! # Finite dimension from first derivative bounds on a compact Harris quotient -/

noncomputable section

open scoped BoundedContinuousFunction
open Filter Set
open scoped Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "exp₁" => harrisUnitaryExp n I d

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "Q" => LeftQuotient Δ
local notation "q" => leftQuotientMap Δ
local notation "FΔ" => harrisUnitarySmoothQuotient n I d Δ
local notation "Dᵣ" => harrisUnitaryRealRightAction Δ

private theorem hasDerivAt_exp_path (Y : 𝔤₀) (f : FΔ) (u : G¹) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f.val (q (u * exp₁ (t • Y))))
      ((Dᵣ Y f).val (q (u * exp₁ (s • Y)))) s :=
  harrisUnitaryRealRightAction_hasDerivAt_exp Δ Y f (q u) s

variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ (HarrisUnitaryLieModel n I d))
  (S : Submodule ℂ (harrisUnitarySmoothQuotient n I d Δ))

private theorem norm_derivative_le_basis_sum (C : ι → ℝ)
    (hC : ∀ i (f : S), (∀ x : Q, ‖f.val.val x‖ ≤ 1) →
      ∀ x : Q, ‖(Dᵣ (b i) f.val).val x‖ ≤ C i)
    (f : S) (hf : ∀ x : Q, ‖f.val.val x‖ ≤ 1) (Y : 𝔤₀) (x : Q) :
    ‖(Dᵣ Y f.val).val x‖ ≤ ∑ i, ‖b.repr Y i‖ * C i := by
  have hl : (Dᵣ Y f.val).val x = ∑ i, b.repr Y i • (Dᵣ (b i) f.val).val x := by
    calc
      _ = (Dᵣ (∑ i, b.repr Y i • b i) f.val).val x :=
        congrArg (fun Z : 𝔤₀ => (Dᵣ Z f.val).val x) (b.sum_repr Y).symm
      _ = _ := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply]
  rw [hl]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC i f hf x) (norm_nonneg _))

private theorem equicontinuous_smoothQuotient_unitBall (C : ι → ℝ)
    (hC : ∀ i (f : S), (∀ x : Q, ‖f.val.val x‖ ≤ 1) →
      ∀ x : Q, ‖(Dᵣ (b i) f.val).val x‖ ≤ C i) :
    Equicontinuous (fun f : {f : S // ∀ x : Q, ‖f.val.val x‖ ≤ 1} => f.val.val.val) := by
  classical
  intro x
  induction x using Quotient.inductionOn with
  | h u =>
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    let h := isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)
    let e := h.chart u
    let B : 𝔤₀ → ℝ := fun Y => ∑ i, ‖b.repr Y i‖ * C i
    have hB : Continuous B := by
      have hcoord (i : ι) : Continuous fun Y : 𝔤₀ => b.repr Y i :=
        (continuous_apply i).comp b.equivFun.toContinuousLinearEquiv.continuous
      exact continuous_finsetSum _ fun i _ => (hcoord i).norm.mul continuous_const
    have hu : u ∈ e.source := by change _ ∈ h.nhdOne; simpa using h.one_mem_nhdOne
    have he : ContinuousAt e u := e.continuousOn.continuousAt (e.open_source.mem_nhds hu)
    have hBu : B (e u) < ε := by
      rw [h.chart_self]
      simpa only [B, map_zero, Finsupp.zero_apply, norm_zero, zero_mul, Finset.sum_const_zero]
    change ∀ᶠ x in 𝓝 (q u), _
    rw [← (leftQuotient_isOpenQuotientMap Δ).map_nhds_eq u, Filter.eventually_map]
    filter_upwards [e.open_source.mem_nhds hu,
      (hB.continuousAt.comp he).preimage_mem_nhds
        ((isOpen_lt continuous_id continuous_const).mem_nhds hBu)]
      with v hv hvB f
    let Y := e v
    have hvEq : u * exp₁ Y = v := e.left_inv hv
    have hnorm := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s _ => (hasDerivAt_exp_path Δ Y f.val.val u s).hasDerivWithinAt)
      (fun s _ => norm_derivative_le_basis_sum Δ b S C hC f.val f.property Y
        (q (u * exp₁ (s • Y))))
    have h0 : exp₁ (0 : 𝔤₀) = 1 := h.expG_zero
    change dist (f.val.val.val (q u)) (f.val.val.val (q v)) < ε
    rw [dist_comm, dist_eq_norm]
    apply lt_of_le_of_lt _ hvB
    show ‖_‖ ≤ ∑ i, ‖b.repr Y i‖ * C i
    simpa only [one_smul, zero_smul, h0, mul_one, hvEq] using hnorm

variable [CompactSpace (LeftQuotient Δ)]

private def boundedSmoothQuotient : FΔ →ₗ[ℂ] (Q →ᵇ ℂ) where
  toFun f := BoundedContinuousFunction.mkOfCompact
    ⟨f.val, continuous_harrisUnitarySmoothQuotient Δ f⟩
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

/-- A subspace of smooth functions on a compact Harris left quotient is finite
dimensional if the supremum unit ball has bounded first derivatives in a real
Lie algebra basis. -/
theorem finiteDimensional_harrisUnitarySmoothQuotient_of_derivative_bounds
    (C : ι → ℝ)
    (hC : ∀ i (f : S), (∀ x : Q, ‖f.val.val x‖ ≤ 1) →
      ∀ x : Q, ‖(Dᵣ (b i) f.val).val x‖ ≤ C i) :
    FiniteDimensional ℂ S := by
  let F : S →ₗ[ℂ] (Q →ᵇ ℂ) := (boundedSmoothQuotient Δ).comp S.subtype
  let T := LinearMap.range F
  let A : Set (Q →ᵇ ℂ) := Subtype.val '' Metric.closedBall (0 : T) 1
  have hA (v : Q →ᵇ ℂ) (hv : v ∈ A) : ‖v‖ ≤ 1 := by
    obtain ⟨v', hv', rfl⟩ := hv
    simpa [Metric.mem_closedBall, dist_zero_right] using hv'
  have hEqui := equicontinuous_smoothQuotient_unitBall Δ b S C hC
  have hAEqui : Equicontinuous ((↑) : A → Q → ℂ) := by
    intro x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (hEqui x) ε hε] with y hy v
    obtain ⟨⟨v', hv'⟩, hvB, hvEq⟩ := v.property
    obtain ⟨f, hf⟩ := hv'
    have hvEq' : v' = v.val := hvEq
    have hfB (z : Q) : ‖f.val.val z‖ ≤ 1 := by
      change ‖F f z‖ ≤ 1
      rw [hf]
      exact (BoundedContinuousFunction.norm_coe_le_norm v' z).trans
        (by rw [hvEq']; exact hA v.val v.property)
    change dist (v.val x) (v.val y) < ε
    rw [← hvEq', ← hf]
    exact hy ⟨f, hfB⟩
  have hCompact := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) 1)
    (isCompact_closedBall _ _) A (fun v x hv => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (v.norm_coe_le_norm x).trans (hA v hv)) hAEqui
  have hT : FiniteDimensional ℂ T := by
    refine .of_totallyBounded_nhds_zero ℂ (Metric.closedBall_mem_nhds 0 zero_lt_one) ?_
    exact (totallyBounded_preimage isUniformEmbedding_subtype_val.isUniformInducing
      hCompact.totallyBounded).subset
        (fun x hx => show x ∈ Subtype.val ⁻¹' closure A from subset_closure ⟨x, hx, rfl⟩)
  let i : S →ₗ[ℂ] T := F.codRestrict T (fun f => ⟨f, rfl⟩)
  have : FiniteDimensional ℂ T := hT
  have hinj : Function.Injective i := by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    exact funext fun x => congrArg (fun v : T => v.val x) h
  exact FiniteDimensional.of_injective i hinj

end Langlands.Shimura
