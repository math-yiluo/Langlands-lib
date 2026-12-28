import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitScale
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootIntegrals
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReturnIntegral

/-! # Regular extensions for a change of root volumes -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic _root_.MeasureTheory Set
open scoped NNReal Manifold

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R}

namespace WeylLift.MeromorphicFamily

variable {w : WeylLift P Q} [MeasurableSpace w.domain] [BorelSpace w.domain]
  {μ η : Measure w.domain} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x : P.ComplexDual}
  {N : w.MeromorphicFamily σ x} {c : P.ComplexDual → ℂ}

/-- Keep the multiplier and scale the family in proportion to the measure. -/
theorem ByIntegral.changeVolume (h : N.ByIntegral μ c)
    (hμ : w.MeasureLaw μ) (hm : μ ≠ 0) (hη : w.MeasureLaw η) (hn : η ≠ 0) :
    (N.scale (isMeromorphicOn_const ((w.quotientScale η μ : ℝ) : ℂ))).ByIntegral η c := by
  obtain ⟨hq, he⟩ := w.quotientScale_spec η μ hη hn hμ hm
  have hs := h.smul hq 1
  simp only [one_mul, ← he] at hs
  exact hs

end WeylLift.MeromorphicFamily

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

namespace RootBases

variable {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {B : RootBases S}
  (C : RootBases S) {r s : ℝ≥0} (hs : s ≠ 0) {hr : r ≠ 0}
  {hi : σ.IsIrreducible} {hu : σ.IsUnitary} {c : RatioMultiplier S}

/-- The measure ratio is computed separately for each ordered pair of labels. -/
def volumeRatio (C B : RootBases S) (s r : ℝ≥0) (i j : CompactLabel S) : ℝ≥0 :=
  (i.lift.ratio j.lift).quotientScale (C.quotient s i.lift j.lift) (B.quotient r i.lift j.lift)

theorem normalizes_changeBases (i j : CompactLabel S) {A : RatioFamily σ i j}
    (h : (B.integral hr hi hu c i j).Normalizes A) :
    (C.integral hs hi hu c i j).Normalizes
      (A.scale (isMeromorphicOn_const ((C.volumeRatio B s r i j : ℝ) : ℂ))) := by
  let J := B.integral hr hi hu c i j
  have hA : A.ByIntegral (B.quotient r i.lift j.lift) (c.scalar i j) :=
    ⟨_, J.mero, J.J, J.integral, h⟩
  have := B.finite r i.lift j.lift hr
  have := C.finite s i.lift j.lift hs
  obtain ⟨_, _, _, hK, hN⟩ := hA.changeVolume (B.measureLaw r i.lift j.lift hr)
    (B.nonzero r i.lift j.lift hr) (C.measureLaw s i.lift j.lift hs) (C.nonzero s i.lift j.lift hs)
  exact RatioIntegral.normalizes_of_integral hN hK ⟨univ, isOpen_univ, univ_nonempty, fun _ _ => rfl⟩

/-- Transport regularity, with no assertion about inverse operators for a changed measure. -/
def changeBases (A : Normalization (B.integral hr hi hu c)) :
    Normalization (C.integral hs hi hu c) where
  family i j := (A.family i j).scale (isMeromorphicOn_const ((C.volumeRatio B s r i j : ℝ) : ℂ))
  normalizes i j := normalizes_changeBases C hs i j (A.normalizes i j)

end RootBases
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
