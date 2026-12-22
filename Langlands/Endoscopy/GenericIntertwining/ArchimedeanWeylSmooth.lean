import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylContinuation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamber

/-! # Smooth tests of Weyl integrals and their continuations -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open MeasureTheory Set
open scoped Manifold _root_.Topology

universe u v b i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {x : P.ComplexDual} {y : Q.ComplexDual}

/-- A varying smooth input, paired with a fixed linear functional after
transport to the target model at `y`. -/
def smoothTest (F : ∀ ν, P.normalizedInductionSmooth σ ν)
    (L : Q.normalizedInductionSmooth (w.act σ) y →ₗ[ℂ] ℂ) (ν : P.ComplexDual) :
    w.Operator σ ν →ₗ[ℂ] ℂ where
  toFun A := L (flatTransport (w.act σ) (w.parameter ν) y (A (F ν)))
  map_add' A B := by
    change L (flatTransport (w.act σ) _ y (A (F ν) + B (F ν))) = _
    rw [map_add, map_add]
  map_smul' c A := by
    change L (flatTransport (w.act σ) _ y (c • A (F ν))) = _
    rw [map_smul, map_smul]
    rfl

variable {F : ∀ ν, P.normalizedInductionSmooth σ ν}
  {L : Q.normalizedInductionSmooth (w.act σ) y →ₗ[ℂ] ℂ}

theorem differentiableOn_smoothTest (hσ : σ.IsUnitary) {U : Set P.ComplexDual}
    {A : ∀ ν, w.Operator σ ν} (hc : ∀ ν ∈ U, w.SmoothContinuous (A ν))
    (h : ∀ {r} (H : P.normalizedInductionSmooth σ r)
      (D : Q.normalizedInductionSpace (w.act σ) y →L[ℂ] ℂ),
      DifferentiableOn ℂ (fun ν => w.hilbertTest H y D ν (A ν)) U)
    (hF : FlatCombination σ id F)
    (hL : Continuous[Q.smoothInductionTopology (w.act σ) y, inferInstance] L) :
    DifferentiableOn ℂ (fun ν => w.smoothTest F L ν (A ν)) U := by
  let N (ν : P.ComplexDual) := L.comp
    ((flatTransport (w.act σ) (w.parameter ν) y).toLinearMap.comp (A ν).toLinearMap)
  refine hF.differentiableOn N ?_
  intro r H
  exact differentiableOn_smoothPictureCoefficient (A := A) (p := id) (q := w.parameter)
    hσ (fun g => hσ (w.levi g)) differentiable_id w.parameterEquiv.differentiable
    hc h H L hL

variable [MeasurableSpace w.domain] {μ : Measure w.domain}

/-- Weak holomorphy in the smooth picture throughout an open region of
absolute weight convergence, including entire combinations of flat inputs. -/
theorem differentiableOn_smoothTest_of_realizes [BorelSpace w.domain]
    (hσ : σ.IsUnitary) {U : Set P.ComplexDual} (hU : IsOpen U)
    (hw : ∀ ν ∈ U, Integrable (w.weight ν) μ)
    {J : ∀ ν, w.Operator σ ν} (hJ : ∀ ν ∈ U, w.Realizes μ (J ν))
    (hF : FlatCombination σ id F)
    (hL : Continuous[Q.smoothInductionTopology (w.act σ) y, inferInstance] L) :
    DifferentiableOn ℂ (fun ν => w.smoothTest F L ν (J ν)) U :=
  w.differentiableOn_smoothTest hσ
    (fun ν hν => w.continuous_of_realizes hσ (hw ν hν) (hJ ν hν))
    (fun H D => (w.analyticOnNhd_embed hσ hU hw hJ H y D).differentiableOn) hF hL

namespace Continuation

variable {w} (a : w.Continuation σ μ)

/-- The same scalar denominators clear every smooth dual test of every
entire combination of flat sections. -/
theorem regular_smooth (hσ : σ.IsUnitary) (hF : FlatCombination σ id F)
    (hL : Continuous[Q.smoothInductionTopology (w.act σ) y, inferInstance] L) :
    a.toMeromorphicExhaustion.Regular (w.smoothTest F L) := fun j =>
  w.differentiableOn_smoothTest hσ (a.continuous_num j)
    (fun H D => a.regular H y D j) hF hL

theorem meromorphic_smooth (hσ : σ.IsUnitary) (H : P.normalizedInductionSmooth σ x)
    (hL : Continuous[Q.smoothInductionTopology (w.act σ) y, inferInstance] L) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (smoothPictureCoefficient x y a.value H L) a.domain :=
  (a.regular_smooth hσ (.flat H) hL).meromorphic

theorem meromorphic_smooth_comp {E : Type i} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E → P.ComplexDual} (hp : a.AdmissibleMap p)
    (hσ : σ.IsUnitary) (H : P.normalizedInductionSmooth σ x)
    (hL : Continuous[Q.smoothInductionTopology (w.act σ) y, inferInstance] L) :
    IsMeromorphicOn 𝓘(ℂ, E) (smoothPictureCoefficient x y (fun z => a.value (p z)) H L)
      (p ⁻¹' a.domain) :=
  (a.regular_smooth hσ (.flat H) hL).meromorphic_comp hp

theorem meromorphicOn_smooth_curve {p : ℂ → P.ComplexDual} (hp : a.AdmissibleMap p)
    (hσ : σ.IsUnitary) (H : P.normalizedInductionSmooth σ x)
    (hL : Continuous[Q.smoothInductionTopology (w.act σ) y, inferInstance] L) :
    MeromorphicOn (smoothPictureCoefficient x y (fun z => a.value (p z)) H L) univ :=
  (a.regular_smooth hσ (.flat H) hL).meromorphicOn_curve hp

end Continuation

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
