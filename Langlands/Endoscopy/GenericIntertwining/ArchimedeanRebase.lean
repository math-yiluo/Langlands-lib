import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitImaginary
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPullback

/-! # Changing the compact picture of a meromorphic Weyl family -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
  Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  _root_.MeasureTheory Set
open scoped Manifold
open private move move_embed from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPullback

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {x ν : P.ComplexDual}

namespace WeylLift.MeromorphicFamily

variable {w : WeylLift P Q} {A B : w.MeromorphicFamily σ x}

private theorem transport_finite (x : P.ComplexDual) {F : P.normalizedInductionSmooth σ ν}
    (hF : F ∈ kFiniteVectors (Ind P σ ν) R.maximalCompact) :
    flatTransport σ ν x F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact :=
  map_mem_kFiniteVectors_of_intertwines_subgroup (flatTransport σ ν x).toLinearMap
    R.maximalCompact (flatTransport_ind σ ν x) hF

/-- Every scalar test in the new picture equals a scalar test in the old one. -/
theorem change_tests {T : ∀ t, w.Operator σ t} {C : (P.ComplexDual → ℂ) → Prop}
    (h : Tested x (w.parameter x) T C) (y : P.ComplexDual) :
    Tested y (w.parameter y) T C := by
  intro F hF L
  let M := L.comp (move (w.act σ) (w.parameter x) (w.parameter y)).toContinuousLinearEquiv.toContinuousLinearMap
  have e : pictureCoefficient x (w.parameter x) T (flatTransport σ y x F) M =
      pictureCoefficient y (w.parameter y) T F L := by
    funext t
    change L (move (w.act σ) (w.parameter x) (w.parameter y)
      (Q.normalizedInductionEmbed _ _ (inPicture x (w.parameter x) (T t) (flatTransport σ y x F)))) = _
    rw [move_embed, Wall.picture_change]
    rfl
  rw [← e]
  exact h _ (transport_finite x hF) M

/-- Keep all operators and their regular domain, changing only the base used
for flat transport and the Hilbert tests. -/
def rebase (A : w.MeromorphicFamily σ x) (y : P.ComplexDual) : w.MeromorphicFamily σ y where
  regular := A.regular
  op := A.op
  mero := change_tests (w := w) A.mero y

theorem RegularAt.rebase (h : A.RegularAt ν) (y : P.ComplexDual) : (A.rebase y).RegularAt ν :=
  ⟨h.continuous, change_tests (w := w) h.test y⟩

theorem Agrees.rebase (h : A.Agrees B) (y : P.ComplexDual) : (A.rebase y).Agrees (B.rebase y) := by
  intro t ht F hF
  change inPicture y (w.parameter y) (A.op t) F = inPicture y (w.parameter y) (B.op t) F
  rw [← Wall.picture_change (ν := x) (μ := w.parameter x) (A.op t) F,
    h t ht _ (transport_finite x hF), Wall.picture_change]

theorem FromIntegral.rebase [MeasurableSpace w.domain] {μ : Measure w.domain}
    (h : A.FromIntegral μ) (y : P.ComplexDual) : (A.rebase y).FromIntegral μ := h

theorem NormalizedBy.rebase {c : P.ComplexDual → ℂ} {D : Set P.ComplexDual}
    {hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c D}
    (h : A.NormalizedBy B hc) (y : P.ComplexDual) :
    (A.rebase y).NormalizedBy (B.rebase y) hc :=
  ⟨⟨h.regular.mem, h.regular.continuous⟩, h.agrees.rebase y⟩

end WeylLift.MeromorphicFamily

namespace SplitRadical

/-- Use one normalized family based at `x` for the split comparison at any
imaginary parameter `ν`. -/
theorem normalizedIntegral_rebase {F : Type*} [RCLike F] [MeasurableSpace F]
    {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) (μ : AdditiveHaarMeasure F)
    {w : WeylLift P P} [MeasurableSpace w.domain] {J N : w.MeromorphicFamily σ x}
    {r : ℝ} (hr : 0 < r) {A : GradedFactor} (hν : ∀ X, (ν X).re = 0)
    (hJ : J.FromIntegral (p.quotientMeasure μ w))
    (hN : N.NormalizedBy J (P.wallEval_meromorphic (pinned_meromorphic A) (p.wallVector_ne hr))) :
    p.NormalizedIntegral μ hr A (N.rebase ν) :=
  p.normalizedIntegral_of_normalizedBy μ hr hν (hJ.rebase ν) (hN.rebase ν)

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
