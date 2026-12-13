import Langlands.Analysis.LocalHaarIntegrability
import Langlands.Representation.Archimedean.AdjointDiscriminantSplitting
import Langlands.Representation.Archimedean.NilpotentNormalDiscriminant
import Langlands.Representation.Archimedean.RealNilpotentSliceChart

/-! # Local integrability across the adjoint nilpotent set -/

noncomputable section

open Filter LieAlgebra Module MeasureTheory Set
open scoped ContDiff Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)]

local notation "Z" => LieSubmodule.toSubmodule (LieAlgebra.center ℝ L)
local notation "S" => derivedSeries ℝ L 1
local notation "S₀" => LieSubmodule.toSubmodule S
local notation "xᴰ" x => derivedPart (K := ℝ) (x : L)
local notation "F" => inverseSqrtRealAdjointDiscriminant

variable {x : L}

/-- The inverse square-root discriminant restricted to the normal directions of
an affine nilpotent slice in the derived ideal. -/
def nilpotentSliceInverseSqrt (D : NilpotentNormalEulerData (xᴰ x)) (w : D.normal) : ℝ :=
  F ((xᴰ x) + (w : S))

theorem inverseSqrt_realNilpotentSlice {d : ℕ} (b : Fin d → L)
    (D : NilpotentNormalEulerData (xᴰ x)) (p : ((Fin d → ℝ) × Z) × D.normal) :
    F (realNilpotentSlice b x D.normal p) = nilpotentSliceInverseSqrt D p.2 := by
  change F (adjointParameterProduct b p.1.1 (x + ((p.1.2 : L) + ((p.2 : S) : L)))) = _
  rw [← realAdjointParameterLieEquiv_apply, inverseSqrtRealAdjointDiscriminant_lieEquiv,
    add_left_comm x]
  unfold nilpotentSliceInverseSqrt inverseSqrtRealAdjointDiscriminant
  rw [realAdjointDiscriminant_add_center p.1.2.2, realAdjointDiscriminant_derivedPart,
    map_add, derivedPart_coe]

variable [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 1500000 in
/-- At a nilpotent point, local integrability away from its nilpotent rank bound
suffices to prove local integrability at the point itself. -/
theorem integrableAtFilter_inverseSqrt_of_nilpotent [Nontrivial S] [LieAlgebra.IsKilling ℝ S]
    (hx : IsNilpotent (ad ℝ L x))
    (hoff : ∀ y : L, y ∉ adjointNilpotentRankSet (finrank ℝ (ad ℝ L x).range) →
      IntegrableAtFilter F (𝓝 y) μ) : IntegrableAtFilter F (𝓝 x) μ := by
  have hxD := (isNilpotent_ad_iff_derivedPart (K := ℝ) x).mp hx
  obtain ⟨D⟩ := nilpotentNormalEulerData_nonempty (xᴰ x) hxD
  obtain ⟨d, b, e, J, h0, _, heq, he, hi⟩ := exists_realNilpotentSlice_chart D isOpen_univ (mem_univ x)
  let U := (Fin d → ℝ) × Z
  let W := D.normal
  let V := Fin (finrank ℝ W) → ℝ
  let B : V ≃L[ℝ] W := D.basis.equivFun.symm.toContinuousLinearEquiv
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let σ : Measure U := Measure.addHaar
  let ν : Measure W := (volume : Measure V).map B
  have : ν.IsAddHaarMeasure := B.isAddHaarMeasure_map volume
  have hB (v : V) : IntegrableAtFilter (nilpotentSliceInverseSqrt D) (𝓝 (B v)) ν ↔
      IntegrableAtFilter (F ∘ normalEulerSlice D) (𝓝 v) volume := by
    have hb : MeasurableEmbedding B := B.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← B.map_nhds_eq]
    exact hb.integrableAtFilter_map_iff (μ := volume) (l := 𝓝 v) (f := nilpotentSliceInverseSqrt D)
  have heB (v : V) (hv : ((0 : U), B v) ∈ e.source) :
      IntegrableAtFilter F (𝓝 (e (0, B v))) μ ↔
      IntegrableAtFilter (F ∘ normalEulerSlice D) (𝓝 v) volume := by
    rw [← hB, ← integrableAtFilter_comp_snd_iff σ ν (0 : U)]
    exact integrableAtFilter_smooth_coordinates_iff (σ.prod ν) μ J e he hi hv
      (fun p hp => by rw [heq hp, inverseSqrt_realNilpotentSlice])
  let a : V → U × W := fun v => (0, B v)
  have ha : Tendsto a (𝓝 0) (𝓝 0) := by
    have h : Continuous a := continuous_const.prodMk B.continuous
    have ha0 : a 0 = 0 := by change ((0 : U), B 0) = _; rw [map_zero]; rfl
    exact ha0 ▸ h.tendsto 0
  have hgood := ha.eventually ((e.open_source.eventually_mem h0).and
    (eventually_realNilpotentSlice_mem_rankSet_iff b D hx))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hgood
  have hOff : LocallyIntegrableOn (F ∘ normalEulerSlice D) (Metric.closedBall (0 : V) r \ {0}) volume := by
    intro v hv
    obtain ⟨hv₁, hv₂⟩ := hball hv.1
    refine ((heB v hv₁).mp ?_).filter_mono nhdsWithin_le_nhds
    apply hoff
    change e (a v) ∉ _
    rw [heq hv₁, hv₂]
    exact fun h => hv.2 (B.injective (h.trans (map_zero B).symm))
  have hI := integrableOn_normalEulerSlice D hxD volume hr hOff
  have hzero : ((0 : U), B 0) ∈ e.source := by rw [map_zero]; exact h0
  have ht := (heB 0 hzero).mpr ⟨_, Metric.closedBall_mem_nhds 0 hr, hI⟩
  have hex : e ((0 : U), B 0) = x := by
    rw [map_zero]
    exact (heq h0).trans (realNilpotentSlice_zero b x W)
  rwa [hex] at ht

/-- Descending induction on the rank of the adjoint endomorphism. -/
theorem locallyIntegrable_inverseSqrt_of_nonNilpotent [Nontrivial S] [LieAlgebra.IsKilling ℝ S]
    (hoff : ∀ y : L, ¬ IsNilpotent (ad ℝ L y) → IntegrableAtFilter F (𝓝 y) μ) :
    LocallyIntegrable F μ := by
  intro x
  suffices h : ∀ n : ℕ, ∀ y : L, finrank ℝ L - finrank ℝ (ad ℝ L y).range = n →
      IntegrableAtFilter F (𝓝 y) μ from h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy
    by_cases hn : IsNilpotent (ad ℝ L y)
    · apply integrableAtFilter_inverseSqrt_of_nilpotent μ hn
      intro z hz
      by_cases hzn : IsNilpotent (ad ℝ L z)
      · have hlt : finrank ℝ (ad ℝ L y).range < finrank ℝ (ad ℝ L z).range :=
          lt_of_not_ge fun h => hz ⟨hzn,h⟩
        have hle := (ad ℝ L z).range.finrank_le
        exact ih _ (by omega : finrank ℝ L - finrank ℝ (ad ℝ L z).range < n) z rfl
      · exact hoff z hzn
    · exact hoff y hn

end Langlands.Archimedean
