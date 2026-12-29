import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallGraphComparison
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinedTests

/-! # Transfer of wall integrals through compact-finite lifts -/

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory Wall Filter Set
open scoped _root_.Topology

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

private theorem finite_image {x : P.ComplexDual} {y : Q.ComplexDual}
    {δ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
    (J : (Ind P σ x).IntertwiningMap (Ind Q δ y)) {F : P.normalizedInductionSmooth σ x}
    (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    J F ∈ kFiniteVectors (Ind Q δ y) R.maximalCompact := by
  simpa only [inPicture_apply, flatTransport_self] using inPicture_kFinite x y J hF

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace GraphComparison

variable {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup}
  {α : A.ComplexDual} {p : ℂ → P.ComplexDual}
  (c : GraphComparison w W σ τ α)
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
    (hJ : w.Realizes μ J) (hU : W.Realizes ξ U)
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    (c.target x).lift (J F) = U ((c.source x).lift F) := by
  have := t2Space_group Q.zeroLevi
  have hδ : (P.refinementCoefficient A τ).IsUnitary := fun g => hτ ((P.refinementZeroLeviEquiv A).symm g)
  apply Eq.symm
  apply Subtype.ext
  exact q.transfer hμ hq hδ hw hJ hU Q.zeroLevi.maximalCompactHaar
    (fun k => k.val⁻¹) continuous_subtype_val.inv (by simp) compact_inv F ((c.source x).lift F)
    ((c.target x).lift (J F)).val (ParabolicPair.continuous_of_mem_normalizedInductionSmooth
      ((c.target x).lift (J F)).property) (c.averages x hadm F hF (J F) (finite_image J hF))

set_option maxHeartbeats 800000 in
include hadm hτ in
theorem matches_forward {J : ∀ z, w.Operator σ (p z)}
    {U : ∀ z, W.Operator (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A α (p z))}
    (h : WeylLift.RefinementIntegralComparison μ ξ J U) (y : P.ComplexDual) :
    (c.source y).Matches (c.target y) J U := by
  intro F hF
  obtain ⟨t, ht⟩ := h.common
  refine ⟨t, ht.mono fun z hz => ?_⟩
  have he := finite_flat (p z) hF
  rw [inPicture_apply, inPicture_apply, c.target_flat (p z) y _ (finite_image (J z) he),
    c.forward hadm hτ h.projection h.law h.preserving hz.1 hz.2.1 hz.2.2 he, c.source_flat _ _ F hF]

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
    {H : Q.normalizedInductionSmooth (w.act σ) (w.parameter x)}
    (hH : H ∈ kFiniteVectors (Ind Q (w.act σ) (w.parameter x)) R.maximalCompact) :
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
  obtain ⟨L, hL, hL'⟩ := c.averages x hadm (w.returning J H)
    (finite_image (w.returning J) hH) H hH d t ht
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
  intro H hH
  obtain ⟨t, ht⟩ := h.common
  refine ⟨t, ht.mono fun z hz => ?_⟩
  have he := finite_flat (w.parameter (p z)) hH
  rw [inPicture_apply, inPicture_apply, c.source_flat (p z) y _ (finite_image (w.returning (J z)) he),
    c.backward hadm hτ hk h.projection h.law h.preserving hz.1 hz.2.1 hz.2.2 he, c.target_flat _ _ H hH]

end Backward

open ArchimedeanFactors WeylLift

variable [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
  [MeasurableSpace W.domain] [MeasurableSpace W.inverseLift.domain]
  {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
  {ξ : Measure W.domain} {ζ : Measure W.inverseLift.domain}
  {H : P.splitPart} {D : WallSpectrum}

/-- Data for a single parameter curve comparing two original continuations with
opposite products of refined integral operators. -/
structure Calculation (w : WeylLift P Q) (W : WeylLift (P.refinement A) (Q.refinement B))
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup)
    [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
    [MeasurableSpace W.domain] [MeasurableSpace W.inverseLift.domain]
    (μ : Measure w.domain) (η : Measure w.inverseLift.domain)
    (ξ : Measure W.domain) (ζ : Measure W.inverseLift.domain) (D : WallSpectrum) (H : P.splitPart) where
  inner : A.ComplexDual
  comparison : GraphComparison w W σ τ inner
  J : w.Continuation σ μ
  K : w.inverseLift.Continuation (w.act σ) η
  p : ℂ → P.ComplexDual
  line : CommonLine J K H p
  U : ∀ z, W.Operator (P.refinementCoefficient A τ) (P.parabolicRefinementParameter A inner (p z))
  V : ∀ z, W.inverseLift.Operator (W.act (P.refinementCoefficient A τ))
    (W.parameter (P.parabolicRefinementParameter A inner (p z)))
  forward : RefinementIntegralComparison μ ξ (fun z => J.value (p z)) U
  backward : RefinementIntegralComparison η ζ (fun z => K.value (w.parameter (p z))) V
  density : ℂ → ℂ
  pair : DensityPair (P.parabolicRefinementParameter A inner (p 0))
    (W.parameter (P.parabolicRefinementParameter A inner (p 0))) U (fun z => W.returning (V z)) density
  agree : density =ᶠ[𝓝[≠] 0] D.density

namespace Calculation

variable [BorelSpace w.domain] [BorelSpace w.inverseLift.domain]
  [BorelSpace W.domain] [BorelSpace W.inverseLift.domain]
  (C : Calculation w W σ τ μ η ξ ζ D H)

set_option maxHeartbeats 1400000 in
theorem lineTests [SFinite μ] [SFinite η] (hw : w.rep ∈ R.maximalCompact)
    (hσ : σ.IsUnitary) (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hτ : τ.IsUnitary) : LineTests C.J C.K D H C.p := by
  have hb := admissible_act hw ha
  have h := C.comparison.matches_forward hb hτ C.forward (C.p 0)
  have h' := C.comparison.matches_backward hb hτ hw C.backward (C.p 0)
  have hJ := (C.J.curveRegularity hσ C.line.forward).compactCurve (C.p 0) (w.parameter (C.p 0))
  have hK := (w.curveRegularity_returning C.K hσ C.line.backward).compactCurve
    (w.parameter (C.p 0)) (C.p 0)
  refine ⟨C.line, ⟨C.p 0, h.productTests h' hJ hK C.pair.forward C.pair.backward hb ha (t := 0) ?_⟩,
    w.parameter (C.p 0), h'.productTests h hK hJ C.pair.backward C.pair.forward ha hb (t := 0) ?_⟩
  · filter_upwards [C.pair.scalar 0, C.agree] with z hz he
    rw [← he]
    exact hz.1
  · filter_upwards [C.pair.scalar 0, C.agree] with z hz he
    rw [← he]
    exact hz.2

include C in
theorem tests [SFinite μ] [SFinite η] (hw : w.rep ∈ R.maximalCompact)
    (hσ : σ.IsUnitary) (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hτ : τ.IsUnitary) : HasLineTests w σ μ η D H :=
  ⟨C.J, C.K, C.p, C.lineTests hw hσ ha hτ⟩

end Calculation
end GraphComparison
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
