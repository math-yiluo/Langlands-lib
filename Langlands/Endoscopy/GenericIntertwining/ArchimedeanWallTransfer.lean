import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallMoments

/-! # Comparison of the convergent Weyl integrals in both directions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory Wall Filter Set
open scoped _root_.Topology

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

namespace WeylLift

variable {S T : ParabolicPair R} {W : WeylLift S T}
  {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  [MeasurableSpace w.domain] [MeasurableSpace W.domain]
  {μ : Measure w.domain} {ξ : Measure W.domain}
  {p : ℂ → P.ComplexDual} {r : ℂ → S.ComplexDual}

/-- Compatible integration measures and a common accumulating set of convergence
for one direction. The refined family can be a composite. -/
structure RefinementIntegralComparison (μ : Measure w.domain) (ξ : Measure W.domain)
    (J : ∀ z, w.Operator σ (p z)) (U : ∀ z, W.Operator δ (r z)) where
  projection : w.Projection W
  law : w.MeasureLaw μ
  preserving : MeasurePreserving projection.push μ ξ
  common : ∃ t : ℂ, ∃ᶠ z in 𝓝[≠] t, Integrable (W.weight (r z)) ξ ∧
    w.Realizes μ (J z) ∧ W.Realizes ξ (U z)

/-- Two continued families agree with their integrals on a common neighborhood
as soon as both parameter curves meet the interiors at the same point. -/
def Projection.integralComparison (q : w.Projection W) (hμ : w.MeasureLaw μ)
    (hq : MeasurePreserving q.push μ ξ) (J : w.Continuation σ μ) (U : W.Continuation δ ξ)
    (hp : Continuous p) (hr : Continuous r) (t : ℂ)
    (ht : p t ∈ interior {s | Integrable (w.weight s) μ})
    (ht' : r t ∈ interior {s | Integrable (W.weight s) ξ}) :
    RefinementIntegralComparison μ ξ (fun z => J.value (p z)) (fun z => U.value (r z)) := by
  refine ⟨q, hμ, hq, t, Eventually.frequently ?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hp.continuousAt.eventually (isOpen_interior.eventually_mem ht),
    hr.continuousAt.eventually (isOpen_interior.eventually_mem ht')] with z hz hz'
  have h : r z ∈ {s | Integrable (W.weight s) ξ} := interior_subset hz'
  exact ⟨h, J.realizes_value hz, U.realizes_value hz'⟩

end WeylLift

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace RefinementComparison

variable {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup}
  {α : A.ComplexDual} {β : B.ComplexDual} {p : ℂ → P.ComplexDual}
  (c : RefinementComparison w W σ τ υ α β)
  (hadm : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
  (hτ : τ.IsUnitary)

private theorem compact_inv (k : Q.zeroLevi.maximalCompact) : ((k.val⁻¹ : Q.zeroLeviSubgroup) : G) ∈
    R.maximalCompact :=
  (SetLike.ext_iff.mp Q.zeroLevi_maximalCompact k.val⁻¹).mp
    (Q.zeroLevi.maximalCompact.inv_mem k.property)

section Forward

variable [MeasurableSpace w.domain] [MeasurableSpace W.domain]
  [BorelSpace w.domain] [BorelSpace W.domain] {μ : Measure w.domain} {ξ : Measure W.domain}
  [SFinite μ] {x : P.ComplexDual}

set_option maxHeartbeats 1000000 in
include hadm hτ in
theorem forward (q : w.Projection W) (hμ : w.MeasureLaw μ) (hq : MeasurePreserving q.push μ ξ)
    {J : w.Operator σ x}
    {U : W.Operator (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α x)}
    (hw : Integrable (W.weight (P.parabolicRefinementParameter A α x)) ξ)
    (hJ : w.Realizes μ J) (hU : W.Realizes ξ U) (F : P.normalizedInductionSmooth σ x) :
    (c.target x).lift (J F) = U ((c.source x).lift F) := by
  have := t2Space_group Q.zeroLevi
  have hδ : (P.refinementCoefficient A τ).IsUnitary := fun g => hτ ((P.refinementZeroLeviEquiv A).symm g)
  apply Eq.symm
  apply Subtype.ext
  exact q.transfer hμ hq hδ hw hJ hU Q.zeroLevi.maximalCompactHaar
    (fun k => k.val⁻¹) continuous_subtype_val.inv (by simp) compact_inv F ((c.source x).lift F)
    ((c.target x).lift (J F)).val (ParabolicPair.continuous_of_mem_normalizedInductionSmooth
      ((c.target x).lift (J F)).property) (c.averages x hadm F (J F))

set_option maxHeartbeats 800000 in
include hadm hτ in
theorem matches_forward {J : ∀ z, w.Operator σ (p z)}
    {U : ∀ z, W.Operator (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α (p z))}
    (h : WeylLift.RefinementIntegralComparison μ ξ J U) (y : P.ComplexDual) :
    (c.source y).Matches (c.target y) J U := by
  intro F _
  obtain ⟨t, ht⟩ := h.common
  refine ⟨t, ht.mono fun z hz => ?_⟩
  rw [inPicture_apply, inPicture_apply, c.target_flat (p z) y,
    c.forward hadm hτ h.projection h.law h.preserving hz.1 hz.2.1 hz.2.2, c.source_flat]

end Forward

section Backward

variable [MeasurableSpace w.inverseLift.domain] [MeasurableSpace W.inverseLift.domain]
  [BorelSpace w.inverseLift.domain] [BorelSpace W.inverseLift.domain]
  {η : Measure w.inverseLift.domain} {ζ : Measure W.inverseLift.domain} [SFinite η]
  {x : P.ComplexDual} (hk : w.rep ∈ R.maximalCompact)

set_option maxHeartbeats 1400000 in
include hadm hτ hk in
theorem backward (q : w.inverseLift.Projection W.inverseLift) (hη : w.inverseLift.MeasureLaw η)
    (hq : MeasurePreserving q.push η ζ) {J : w.inverseLift.Operator (w.act σ) (w.parameter x)}
    {U : W.inverseLift.Operator (W.act (P.refinementCoefficient A τ))
      (W.parameter (P.parabolicRefinementParameter A α x))}
    (hw : Integrable (W.inverseLift.weight (W.parameter (P.parabolicRefinementParameter A α x))) ζ)
    (hJ : w.inverseLift.Realizes η J) (hU : W.inverseLift.Realizes ζ U)
    (H : Q.normalizedInductionSmooth (w.act σ) (w.parameter x)) :
    (c.source x).lift (w.returning J H) = W.returning U ((c.target x).lift H) := by
  have := t2Space_group Q.zeroLevi
  have hδ : (W.act (P.refinementCoefficient A τ)).IsUnitary :=
    fun g => hτ ((P.refinementZeroLeviEquiv A).symm (W.levi g))
  have hm (k : Q.zeroLevi.maximalCompact) : (w.levi k.val⁻¹ : G) ∈ R.maximalCompact := by
    rw [w.conjM]
    exact R.maximalCompact.mul_mem (R.maximalCompact.mul_mem (R.maximalCompact.inv_mem hk)
      (compact_inv k)) hk
  apply Eq.symm
  apply Subtype.ext
  rw [W.returning_apply]
  refine q.transfer hη hq hδ hw hJ hU Q.zeroLevi.maximalCompactHaar
    (fun k => w.levi k.val⁻¹) (w.levi.continuous.comp continuous_subtype_val.inv) (by simp) hm
    H ((c.target x).lift H) ((c.source x).lift (w.returning J H)).val
    (ParabolicPair.continuous_of_mem_normalizedInductionSmooth
      ((c.source x).lift (w.returning J H)).property) ?_
  intro d t ht
  obtain ⟨L, hL, hL'⟩ := c.averages x hadm (w.returning J H) H d t ht
  refine ⟨L, fun g => ?_, fun g => ?_⟩
  · have e (m : Q.zeroLeviSubgroup) : w.inverseLift.levi (w.levi m) = m := w.levi.symm_apply_apply m
    simp only [e]
    exact hL' g
  · have e := hL g
    rw [w.returning_apply] at e
    exact e

set_option maxHeartbeats 1000000 in
include hadm hτ hk in
theorem matches_backward {J : ∀ z, w.inverseLift.Operator (w.act σ) (w.parameter (p z))}
    {U : ∀ z, W.inverseLift.Operator (W.act (P.refinementCoefficient A τ))
      (W.parameter (P.parabolicRefinementParameter A α (p z)))}
    (h : WeylLift.RefinementIntegralComparison η ζ J U) (y : P.ComplexDual) :
    (c.target y).Matches (c.source y) (fun z => w.returning (J z)) (fun z => W.returning (U z)) := by
  intro H _
  obtain ⟨t, ht⟩ := h.common
  refine ⟨t, ht.mono fun z hz => ?_⟩
  rw [inPicture_apply, inPicture_apply, c.source_flat (p z) y,
    c.backward hadm hτ hk h.projection h.law h.preserving hz.1 hz.2.1 hz.2.2, c.target_flat]

end Backward
end RefinementComparison
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
