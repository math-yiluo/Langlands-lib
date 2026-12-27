import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSmoothSystem
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGalleryEquations

/-! # Normalized smooth integral families for individual Weyl lifts -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive MeasureTheory Set
open Langlands.Analysis.Meromorphic
open scoped NNReal Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel ArchimedeanFactors

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P Q : ParabolicPair R}

namespace WeylLift

namespace MeromorphicFamily

variable {w : WeylLift P Q} {π : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x : P.ComplexDual} [MeasurableSpace w.domain]

/-- A weakly holomorphic family on its regular domain, regular at imaginary
twists, obtained by meromorphic normalization of the specified integral. -/
def SmoothIntegral (A : w.MeromorphicFamily π x) (μ : Measure w.domain)
    {c : P.ComplexDual → ℂ} {U : Set P.ComplexDual}
    (hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U) : Prop :=
  A.SmoothHolomorphic ∧ ∃ J : w.Continuation π μ, A.NormalizedBy (J.family x) hc

variable {A : w.MeromorphicFamily π x} {μ : Measure w.domain} {c : P.ComplexDual → ℂ}
  {U : Set P.ComplexDual} {hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c U}
  (h : A.SmoothIntegral μ hc)

include h

theorem SmoothIntegral.regular : A.RegularOnImaginary := h.2.choose_spec.regular

theorem SmoothIntegral.meromorphic (hu : π.IsUnitary)
    (F : P.normalizedInductionSmooth π x)
    (L : Q.normalizedInductionSmooth (w.act π) (w.parameter x) →ₗ[ℂ] ℂ)
    (hL : Continuous[Q.smoothInductionTopology (w.act π) (w.parameter x), inferInstance] L) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual)
      (smoothPictureCoefficient x (w.parameter x) A.op F L) A.regular :=
  h.1.meromorphic hu h.2.choose_spec F L hL

/-- The integral formula holds on the common regular part of the initial
convergence region, for arbitrary smooth vectors and every evaluation point. -/
theorem SmoothIntegral.integral (hu : π.IsUnitary) {t : P.ComplexDual}
    (ha : t ∈ A.regular) (hc' : t ∈ U) (ht : t ∈ interior {s | Integrable (w.weight s) μ})
    (F : P.normalizedInductionSmooth π t) (g : G) :
    Integrable (w.kernel F g) μ ∧ (A.op t F).val g = c t • ∫ n, w.kernel F g n ∂μ := by
  obtain ⟨J,hJ⟩ := h.2
  have hj : t ∈ J.domain := by
    refine ⟨0, ?_, ?_⟩
    · rwa [w.shiftedRegion_zero]
    · rw [J.initial]
      exact one_ne_zero
  have he := hJ.agrees.specialize hu (hJ.regular.at_mem ha)
    (regularAt_of_mem ⟨hc', hj⟩ ((J.continuous_value t).smul (c t)))
  change A.op t = c t • J.value t at he
  obtain ⟨hi,hg⟩ := J.realizes_value ht F g
  rw [he, hg, Representation.IntertwiningMap.smul_apply]
  exact ⟨hi, rfl⟩

end MeromorphicFamily

namespace CompactLabel

variable {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {I : ∀ i j, RatioIntegral σ i j}

namespace Normalization

variable (A : Normalization I) (i j : CompactLabel S) {w : WeylLift i.pair j.pair}
  (hw : i.lift.ratio j.lift = w)

/-- Regard the ratio family as a family for the given exact lift. -/
def onLift (hw : i.lift.ratio j.lift = w) : w.MeromorphicFamily (i.lift.act σ) (i.lift.parameter 0) :=
  (A.family i j).reindex hw rfl rfl

theorem onLift_domain : i.lift.parameter ⁻¹' (A.onLift i j hw).regular = A.system.domain i j := by
  subst w
  rfl

theorem onLift_apply (t : S.ComplexDual)
    (F : i.pair.normalizedInductionSmooth (i.lift.act σ) (i.lift.parameter t)) :
    ((A.onLift i j hw).op (i.lift.parameter t) F).val = (A.system.op i j t F).val := by
  subst w
  exact (i.lift.ratioOperator_apply j.lift ((A.family i j).op (i.lift.parameter t)) F).symm

private local instance (v : WeylLift P Q) : MeasurableSpace v.domain := borel _

variable {B : RootBases S} {r : ℝ≥0} {hr : r ≠ 0} {hi : σ.IsIrreducible} {hu : σ.IsUnitary}
  {c : RatioMultiplier S} {N : Normalization (B.integral hr hi hu c)}

theorem Smooth.onLift (h : N.Smooth) :
    (N.onLift i j hw).SmoothIntegral (B.rootVolume r j.lift w) (c.mero i j) := by
  subst w
  exact ⟨h i j, B.continuation hr hi hu i j, N.normalizes i j⟩

end Normalization

theorem unit_ratio (w : WeylLift S Q) : (unitLift S).ratio w = w := by
  apply eq_of_rep
  simp [ratio, unitLift]

namespace Normalization

variable (A : Normalization I) (w : WeylLift S Q) (hk : w.rep ∈ R.maximalCompact)

/-- The normalized operator with the original source and the literal target
of a compact lift. -/
def atCompactLift : w.MeromorphicFamily σ 0 :=
  A.onLift (baseLabel S) ⟨Q,w,hk⟩ (unit_ratio w)

theorem atCompactLift_op (t : S.ComplexDual) :
    (A.atCompactLift w hk).op t = A.system.op (baseLabel S) ⟨Q,w,hk⟩ t := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro F
  exact Subtype.ext (A.onLift_apply (baseLabel S) ⟨Q,w,hk⟩ (unit_ratio w) t F)

theorem atCompactLift_domain :
    (A.atCompactLift w hk).regular = A.system.domain (baseLabel S) ⟨Q,w,hk⟩ :=
  A.onLift_domain (baseLabel S) ⟨Q,w,hk⟩ (unit_ratio w)

private local instance (v : WeylLift P Q) : MeasurableSpace v.domain := borel _

theorem Smooth.atCompactLift {B : RootBases S} {r : ℝ≥0} {hr : r ≠ 0}
    {hi : σ.IsIrreducible} {hu : σ.IsUnitary} {c : RatioMultiplier S}
    {N : Normalization (B.integral hr hi hu c)} (h : N.Smooth) :
    (N.atCompactLift w hk).SmoothIntegral (B.rootVolume r w w)
      (c.mero (baseLabel S) ⟨Q,w,hk⟩) :=
  h.onLift (baseLabel S) ⟨Q,w,hk⟩ (unit_ratio w)

end Normalization
end CompactLabel
end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
