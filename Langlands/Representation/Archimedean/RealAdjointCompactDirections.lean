import Langlands.Representation.Archimedean.HarishChandraFixedSliceBound
import Langlands.Algebra.JacobsonMorozov
import Langlands.Algebra.RealAdjointDisplacementInverse

/-! # Compact directions for adjoint invariant values -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Function LieAlgebra Module NormedSpace Set
open scoped Topology
open Langlands.Algebra

namespace Langlands.Archimedean

open private exp_apply_eigenvector from Langlands.Algebra.RealAdjointDisplacementInverse

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L

local notation "D" => derivedSeries ℝ L 1
local notation "Δ" => realAdjointDiscriminant

/-- Derived unit vectors that cannot be contracted by a factor greater than two
by any single adjoint exponential. -/
def adjointCompactDirections (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] : Set L :=
  {x | ‖x‖ = 1 ∧ x ∈ derivedSeries ℝ L 1 ∧
    ∀ (b : L) (t : ℝ), 1 ≤ 2 * ‖exp (t • continuousRealLieAdjoint b) x‖}

theorem isCompact_adjointCompactDirections : IsCompact (adjointCompactDirections L) := by
  let : ProperSpace L := FiniteDimensional.proper ℝ L
  have hD : IsClosed {x : L | x ∈ D} := (D).toSubmodule.closed_of_finiteDimensional
  have hK : IsClosed (adjointCompactDirections L) := by
    refine (isClosed_eq continuous_norm continuous_const).inter (hD.inter ?_)
    change IsClosed {x : L | ∀ (b : L) (t : ℝ), 1 ≤ 2 * ‖exp (t • continuousRealLieAdjoint b) x‖}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun t => isClosed_le continuous_const
      (continuous_const.mul (exp (t • continuousRealLieAdjoint b)).continuous.norm)
  exact (isCompact_sphere (0 : L) 1).of_isClosed_subset hK fun x hx =>
    Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hx.1)

/-- The compact set avoids the entire adjoint nilpotent set. -/
theorem not_isNilpotent_of_mem_adjointCompactDirections
    (hr : radical ℝ L = center ℝ L) {x : L} (hx : x ∈ adjointCompactDirections L) :
    ¬ IsNilpotent (ad ℝ L x) := by
  intro hn
  let : IsKilling ℝ (L ⧸ center ℝ L) := isKilling_centerQuotient hr
  let : IsKilling ℝ D := isKilling_derived_of_radical_eq_center hr
  let y : D := ⟨x, hx.2.1⟩
  have hy : y ≠ 0 := by
    intro h
    have hz : x = 0 := congrArg Subtype.val h
    simpa [hz] using hx.1
  have hny : IsNilpotent (ad ℝ D y) := by
    have h := (isNilpotent_ad_iff_derivedPart (K := ℝ) (y : L)).mp hn
    rwa [derivedPart_coe] at h
  obtain ⟨b, f, hb⟩ := jacobsonMorozov y hy hny
  have hbx : ⁅(b : L), x⁆ = (2 : ℝ) • x := congrArg Subtype.val (hb.lie_h_e_smul ℝ)
  let t := Real.log (1 / 4) / 2
  have he : (t • continuousRealLieAdjoint (b : L)) x = Real.log (1 / 4) • x := by
    rw [smul_apply, continuousRealLieAdjoint_apply, hbx, smul_smul]
    unfold t
    rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h := hx.2.2 b t
  rw [exp_apply_eigenvector he, Real.exp_log (by norm_num), norm_smul, hx.1] at h
  norm_num at h

/-- Invariance under real adjoint flows, without regularity assumptions. -/
def IsRealAdjointFlowInvariant (f : L → ℝ) : Prop :=
  ∀ (b : L) (t : ℝ) (x : L), f (exp (t • continuousRealLieAdjoint b) x) = f x

theorem IsRealAdjointFlowInvariant.parameterProduct {f : L → ℝ} (hf : IsRealAdjointFlowInvariant f)
    {d : ℕ} (b : Fin d → L) (p : Fin d → ℝ) (x : L) : f (adjointParameterProduct b p x) = f x := by
  induction d with
  | zero => simp [adjointParameterProduct, one_apply_eq_self]
  | succ d ih =>
    rw [adjointParameterProduct, mul_apply_eq_comp, hf, ih]

private theorem adjointFlow_eq (b : L) (t : ℝ) (x : L) :
    exp (t • continuousRealLieAdjoint b) x =
      realAdjointParameterLieEquiv (fun _ : Fin 1 => b) (fun _ => t) x := by
  rw [realAdjointParameterLieEquiv_apply, adjointParameterProduct, adjointParameterProduct, mul_one]

private theorem discriminant_zero_of_nonzero_regular_derived
    (hr : radical ℝ L = center ℝ L) {x : L} (hx : x ∈ D) (hne : x ≠ 0) (hreg : IsRegular ℝ x) :
    Δ (0 : L) = 0 := by
  let : IsKilling ℝ (L ⧸ center ℝ L) := isKilling_centerQuotient hr
  by_contra h
  have h0 := (realAdjointRegular_ker_range hr ((realAdjointDiscriminant_ne_zero_iff _).mp h)).2
  rw [map_zero, LinearMap.ker_zero, finrank_top] at h0
  have hk := (realAdjointRegular_ker_range hr hreg).2.trans h0.symm
  have ha := LinearMap.ker_eq_top.mp (Submodule.eq_top_of_finrank_eq hk)
  have hc : x ∈ center ℝ L := by
    intro y
    rw [← lie_skew, ← LieAlgebra.ad_apply ℝ, ha, LinearMap.zero_apply, neg_zero]
  exact hne ((casimirDerivedProjection_eq_self_of_mem_derived hx).symm.trans
    (casimirDerivedProjection_eq_zero_of_mem_center hc))

set_option maxHeartbeats 850000 in
/-- Preserve the invariant value and discriminant while moving a nonzero
regular derived component to a controlled multiple of a compact direction. -/
theorem exists_adjointCompactDirection_of_regular (hr : radical ℝ L = center ℝ L)
    {f : L → ℝ} (hf : IsRealAdjointFlowInvariant f) {z : L} (hz : z ∈ center ℝ L)
    {x : L} (hx : x ∈ D) (hne : x ≠ 0) (hreg : IsRegular ℝ x) :
    ∃ y ∈ adjointCompactDirections L, ∃ t : ℝ, 0 < t ∧ t ≤ 2 * ‖x‖ ∧
      Δ (t • y) = Δ x ∧ f (z + t • y) = f (z + x) := by
  let : IsKilling ℝ (L ⧸ center ℝ L) := isKilling_centerQuotient hr
  let S := {v : L | v ∈ D ∧ Δ v = Δ x ∧ f (z + v) = f (z + x)}
  let R := (fun v : L => ‖v‖) '' S
  have hxR : ‖x‖ ∈ R := ⟨x, ⟨hx, rfl, rfl⟩, rfl⟩
  have hR : R.Nonempty := ⟨_, hxR⟩
  have h0 := discriminant_zero_of_nonzero_regular_derived hr hx hne hreg
  have hn := (realAdjointDiscriminant_ne_zero_iff _).mpr hreg
  have hopen : IsOpen {v : L | Δ v ≠ Δ x} := isOpen_ne_fun continuous_realAdjointDiscriminant continuous_const
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds
    (show (0 : L) ∈ {v : L | Δ v ≠ Δ x} from by rw [Set.mem_ofPred, h0]; exact Ne.symm hn))
  have hlo : ε ∈ lowerBounds R := by
    rintro _ ⟨v, hv, rfl⟩
    exact le_of_not_gt fun h => hsub (Metric.mem_ball.mpr (by rwa [dist_zero_right])) hv.2.1
  have hpos := hε.trans_le (le_csInf hR hlo)
  have hle (r : ℝ) (hr' : r ∈ R) := csInf_le (show BddBelow R from ⟨ε, hlo⟩) hr'
  obtain ⟨_, ⟨v, hv, rfl⟩, hvt⟩ := exists_lt_of_csInf_lt hR (show sInf R < 2 * sInf R by linarith)
  have hnv := hpos.trans_le (hle _ ⟨v, hv, rfl⟩)
  have hscale : ‖v‖ • (‖v‖⁻¹ • v) = v := smul_inv_smul₀ hnv.ne' v
  refine ⟨‖v‖⁻¹ • v, ⟨by rw [norm_smul, norm_inv, Real.norm_of_nonneg hnv.le, inv_mul_cancel₀ hnv.ne'], (D).smul_mem _ hv.1, ?_⟩,
    ‖v‖, hnv, hvt.le.trans (by gcongr; exact hle _ hxR), by rw [hscale, hv.2.1],
    by rw [hscale, hv.2.2]⟩
  intro b t
  let A := exp (t • continuousRealLieAdjoint b)
  have hvS : A v ∈ S := by
    have hfix : A z = z := by
      have he : (t • continuousRealLieAdjoint b) z = (0 : ℝ) • z := by
        rw [smul_apply, continuousRealLieAdjoint_apply, show ⁅b,z⁆ = 0 from hz b,
          smul_zero, zero_smul]
      exact (exp_apply_eigenvector he).trans (by rw [Real.exp_zero, one_smul])
    refine ⟨?_, ?_, by rw [← hv.2.2, ← show f (A (z + v)) = f (z + v) from hf b t _, map_add, hfix]⟩
    · have h : casimirDerivedProjection (K := ℝ) (A v) = A v := by
        unfold A
        rw [adjointFlow_eq, casimirDerivedProjection_apply_lieEquiv,
          casimirDerivedProjection_eq_self_of_mem_derived hv.1]
      exact h ▸ casimirDerivedProjection_mem_derived (K := ℝ) (A v)
    · unfold A
      rw [adjointFlow_eq, realAdjointDiscriminant_lieEquiv, hv.2.1]
  have hle' : ‖v‖ ≤ 2 * ‖A v‖ := hvt.le.trans (by gcongr; exact hle _ ⟨_, hvS, rfl⟩)
  change 1 ≤ 2 * ‖A (‖v‖⁻¹ • v)‖
  rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hnv.le, mul_left_comm, inv_mul_eq_div]
  exact (one_le_div hnv).mpr hle'

end Langlands.Archimedean
