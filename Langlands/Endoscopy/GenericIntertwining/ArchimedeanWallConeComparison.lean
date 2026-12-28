import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallConePair
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSlope
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinedTests

/-! # Simultaneous comparison of wall integrals with a refined product -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall WeylLift
open _root_.MeasureTheory Filter Set
open scoped _root_.Topology

universe u v b d e

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  [MeasurableSpace w.domain] [BorelSpace w.domain]
  {μ : Measure w.domain} [IsFiniteMeasureOnCompacts μ] {p : ℂ → P.ComplexDual}

namespace WeylLift

variable {S T : ParabolicPair R} {W : WeylLift S T}
  {δ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  [MeasurableSpace W.domain] [BorelSpace W.domain]
  {ξ : Measure W.domain} [IsFiniteMeasureOnCompacts ξ] {r : ℂ → S.ComplexDual}

/-- The two initial regions meet after the same reparametrization of both curves.
The refined operator can be a reduced product. -/
def Projection.coneComparison (q : w.Projection W) (hμ : w.MeasureLaw μ) (hξ : W.MeasureLaw ξ)
    (hq : MeasurePreserving q.push μ ξ) (J : w.Continuation σ μ)
    {U : ∀ z, W.Operator δ (r z)} (hU : W.ConeIntegral ξ U) (e : ℂ ≃ₜ ℂ)
    (hp : w.PositiveSlope (fun z => p (e z))) (hr : W.PositiveSlope (fun z => r (e z))) :
    RefinementIntegralComparison μ ξ (fun z => J.value (p z)) U := by
  refine ⟨q, hμ, hq, ?_⟩
  obtain ⟨a, ha⟩ := w.exists_integrable_inversionCone hμ w.hasOppositeRepresentatives
  obtain ⟨b, hb⟩ := W.exists_integrable_inversionCone hξ W.hasOppositeRepresentatives
  obtain ⟨c, hc⟩ := hU.realizes
  obtain ⟨t, ht, ht'⟩ := ((hp.eventually a).and (hr.eventually (max b c))).exists
  let x := e ((t + 1 : ℝ) : ℂ)
  have hx : t < (e.symm x).re := by simp [x]
  have he : Continuous (fun z => (e.symm z).re) := Complex.continuous_re.comp e.symm.continuous
  refine ⟨x, Eventually.frequently ?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [he.continuousAt.eventually (lt_mem_nhds hx)] with z hz
  have h := ht (e.symm z) (le_of_lt hz)
  have h' := ht' (e.symm z) (le_of_lt hz)
  rw [e.apply_symm_apply] at h h'
  have hi : r z ∈ {s | Integrable (W.weight s) ξ} :=
    interior_subset (hb (W.inversionCone_mono (le_max_left _ _) h'))
  exact ⟨hi, J.realizes_value (ha h), hc z (W.inversionCone_mono (le_max_right _ _) h')⟩

end WeylLift

namespace RefinementComparison.Calculation

variable {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup}
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  [MeasurableSpace W.domain] [BorelSpace W.domain]
  [MeasurableSpace W.inverseLift.domain] [BorelSpace W.inverseLift.domain]
  {η : Measure w.inverseLift.domain} {ξ : Measure W.domain} {ζ : Measure W.inverseLift.domain}
  [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ξ] [IsFiniteMeasureOnCompacts ζ]
  {H : P.splitPart} {D : WallSpectrum} {x : A.ComplexDual} {y : B.ComplexDual} {f : ℂ → ℂ}

set_option maxHeartbeats 1200000 in
/-- Compare both original continuations with one pair of refined products. -/
def ofConePair (C : RefinementComparison w W σ τ υ x y)
    (J : w.Continuation σ μ) (K : w.inverseLift.Continuation (w.act σ) η)
    (hl : CommonLine J K H p) {α : Module.Dual ℝ P.splitPart}
    (hα : α ∈ P.positiveRoots) (hd : P.IsTraceDual α H) (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    (hinner : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    (q : w.Projection W) (q' : w.inverseLift.Projection W.inverseLift)
    (hμ : w.MeasureLaw μ) (hη : w.inverseLift.MeasureLaw η)
    (hξ : W.MeasureLaw ξ) (hζ : W.inverseLift.MeasureLaw ζ)
    (hq : MeasurePreserving q.push μ ξ) (hq' : MeasurePreserving q'.push η ζ)
    (F : W.ConePair ξ ζ (P.refinementCoefficient A τ) (W.act (P.refinementCoefficient A τ))
      (fun z => P.parabolicRefinementParameter A x (p z))
      (fun z => W.parameter (P.parabolicRefinementParameter A x (p z))) f)
    (hf : f =ᶠ[𝓝[≠] 0] D.density) : Calculation w W σ τ υ μ η ξ ζ D H := by
  have hp := PositiveSlope.wall hα hd hi hl.eval
  have hr := hp.refinement q.rep hinner x
  refine ⟨x, y, C, J, K, p, hl, F.A, F.opposite, ?_, ?_, f, ?_, hf⟩
  · exact q.coneComparison hμ hξ hq J F.forward (Homeomorph.refl ℂ) hp hr
  · exact q'.coneComparison hη hζ hq' K F.opposite_integral (Homeomorph.neg ℂ) hp.reverse hr.reverse
  · rw [F.returning_opposite]
    exact F.density

end RefinementComparison.Calculation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
