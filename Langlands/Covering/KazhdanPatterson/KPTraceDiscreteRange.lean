import Langlands.Covering.KazhdanPatterson.KPSimpleTraceFormulaProof
import Langlands.Representation.Unitary.DiscretePartCriteria
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Langlands.Analysis.HilbertSchmidtCompactProof
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Discrete spectrum in the image of a compact integrated action -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
namespace Langlands.Analysis
open MeasureTheory OperatorIdeals Module.End

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (π : Representation ℂ G E)

/-- Commutation with the projections onto closed invariant subspaces of `π`. -/
def CommutesWithInvariantProjections (T : E →L[ℂ] E) : Prop :=
  ∀ (V : Submodule ℂ E) [V.HasOrthogonalProjection],
    (∀ g, ∀ x ∈ V, π g x ∈ V) → V.starProjection ∘L T = T ∘L V.starProjection

variable {π} {T : E →L[ℂ] E}

theorem CommutesWithInvariantProjections.adjoint (hT : CommutesWithInvariantProjections π T) :
    CommutesWithInvariantProjections π T.adjoint := by
  intro V _ hV
  have h := congrArg (ContinuousLinearMap.adjoint (𝕜 := ℂ)) (hT V hV).symm
  have hp : V.starProjection.adjoint = V.starProjection := isSelfAdjoint_starProjection V
  rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hp] at h

/-- A compact operator commuting with the invariant projections takes values
in the discrete part of a unitary representation. -/
theorem CommutesWithInvariantProjections.mem_discretePart
    (hT : CommutesWithInvariantProjections π T) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hc : IsCompactOperator T) (x : E) : T x ∈ discretePart π := by
  let S := T.adjoint ∘L T
  have hs : IsCompactOperator S := hc.clm_comp T.adjoint
  have hsym : S.IsSymmetric := (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric
  let F := fun μ : ℂ => eigenspace S.toLinearMap μ
  have htop : (⨆ μ, F μ).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hs hsym)
  let W := (discretePart π).comap T.toLinearMap
  have hw : IsClosed (W : Set E) := (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  suffices hh : (⨆ μ, F μ) ≤ W by
    have hl := Submodule.topologicalClosure_minimal _ hh hw
    rw [htop] at hl
    exact hl (show x ∈ (⊤ : Submodule ℂ E) from Submodule.mem_top)
  apply iSup_le
  intro μ v hv
  change T v ∈ discretePart π
  have he : S v = μ • v := mem_eigenspace_iff.mp hv
  by_cases hμ : μ = 0
  · have hk : v ∈ S.ker := by change S v = 0; rw [he, hμ, zero_smul]
    rw [show S.ker = T.ker from T.ker_adjoint_comp_self] at hk
    rw [show T v = 0 from hk]
    exact Submodule.zero_mem _
  let : FiniteDimensional ℂ (F μ) := ContinuousLinearMap.finite_dimensional_eigenspace hs μ hμ
  apply mem_discretePart_of_starProjection_mem π hn (T v) ((F μ).map T.toLinearMap)
  intro V _ hV
  have hp (y : E) : V.starProjection (T y) = T (V.starProjection y) :=
    DFunLike.congr_fun (hT V hV) y
  have ha (y : E) : V.starProjection (T.adjoint y) = T.adjoint (V.starProjection y) :=
    DFunLike.congr_fun (hT.adjoint V hV) y
  refine ⟨V.starProjection v, mem_eigenspace_iff.mpr ?_, (hp v).symm⟩
  change T.adjoint (T (V.starProjection v)) = μ • V.starProjection v
  rw [← hp, ← ha, show T.adjoint (T v) = μ • v from he, map_smul]

omit [CompleteSpace E] in
/-- Reflection in an invariant subspace commutes with the action and passes
through Bochner integrals as a continuous linear equivalence. -/
theorem commutesWithInvariantProjections_integral {X : Type*} [MeasurableSpace X]
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (m : Measure X) (j : X → G) (f : X → ℂ)
    (ht : ∀ x, T x = ∫ g, f g • π (j g) x ∂m) : CommutesWithInvariantProjections π T := by
  intro V _ hV
  have hr (g : G) (y : E) : V.reflection (π g y) = π g (V.reflection y) := by
    rw [Submodule.reflection_apply, Submodule.reflection_apply, map_sub, map_nsmul,
      starProjection_map_of_invariant π hn V hV]
  ext1 x
  have he : V.reflection (T x) = T (V.reflection x) := by
    rw [ht, ht]
    change V.reflection.toContinuousLinearEquiv (∫ g, f g • π (j g) x ∂m) = _
    rw [← ContinuousLinearEquiv.integral_comp_comm]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun g => by
      change V.reflection (f g • π (j g) x) = _
      rw [map_smul, hr]
  rw [Submodule.reflection_apply, Submodule.reflection_apply, map_sub, map_nsmul,
    sub_left_inj] at he
  have h2 : (2 : ℂ) • V.starProjection (T x) = (2 : ℂ) • T (V.starProjection x) := by
    simpa only [two_smul] using he
  exact (smul_right_inj (by norm_num : (2 : ℂ) ≠ 0)).mp h2

end Langlands.Analysis

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global Analysis Analysis.OperatorIdeals
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "H" => Lp ℂ 2 ν

/-- The trace-class integral on the split quotient has discrete image for
the action of the original adelic covering group. -/
theorem kpSplitCentreQuotientAction.discrete_range [MeasurableSpace M] {μ : Measure M}
    {f : M → ℂ} {T : H →L[ℂ] H} (ht : ∀ x, T x = ∫ g, f g • kpSplitCentreQuotientAction D ν hν g x ∂μ)
    (hc : IsTraceClass T) (x : H) : T x ∈ discretePart (kpL2RightAction ν hν) := by
  have hn (g) (y : H) : ‖kpL2RightAction ν hν g y‖ = ‖y‖ := (kpL2RightTranslate ν hν g).norm_map y
  have ha (y : H) : T y = ∫ g : M, f g • kpL2RightAction ν hν (Quotient.out g) y ∂μ := by
    rw [ht]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun g => ?_
    have he : kpL2RightAction ν hν (Quotient.out g) = kpSplitCentreQuotientAction D ν hν g := by
      change kpSplitCentreQuotientAction D ν hν (Quotient.mk _ (Quotient.out g)) = _
      rw [Quotient.out_eq]
    simp only [he]
  have hcomm := commutesWithInvariantProjections_integral hn μ (fun g : M => Quotient.out g) f ha
  apply hcomm.mem_discretePart hn _ x
  obtain ⟨B, C, hB, _, hbc⟩ := traceClassFactorization H T hc
  rw [hbc]
  exact (hilbertSchmidtCompact H H B hB).comp_clm C

end Langlands.KazhdanPatterson
