import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootMeasures
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralSystem
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSameLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalInduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFiber
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # Integral systems from root volumes and meromorphic multipliers -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic
open MeasureTheory Set
open scoped NNReal Manifold

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R}

open WeylLift WeylLift.CompactLabel

/-- Meromorphic multipliers expressed in the coordinates of each source label. -/
structure RatioMultiplier (S : ParabolicPair R) where
  scalar : ∀ i : CompactLabel S, CompactLabel S → i.pair.ComplexDual → ℂ
  domain : ∀ i : CompactLabel S, CompactLabel S → Set i.pair.ComplexDual
  mero : ∀ i j, IsMeromorphicOn 𝓘(ℂ, i.pair.ComplexDual) (scalar i j) (domain i j)

namespace RootBases

local instance {P Q : ParabolicPair R} (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
local instance {P Q : ParabolicPair R} (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

variable (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0)
  {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
  (c : RatioMultiplier S)

/-- Unnormalized continuation with the quotient measure in the common root bases. -/
def continuation (i j : CompactLabel S) :
    (i.lift.ratio j.lift).Continuation (i.lift.act σ) (B.quotient r i.lift j.lift) := by
  letI := B.finite r i.lift j.lift hr
  exact (i.lift.ratio j.lift).unnormalized (i.lift.act_irreducible hi) (i.lift.act_unitary hu)
    (B.measureLaw r i.lift j.lift hr)

/-- A ratio integral with a specified meromorphic multiplier. -/
def integral (i j : CompactLabel S) : RatioIntegral σ i j := by
  letI := B.sigmaFinite r i.lift j.lift hr
  exact {
    μ := B.quotient r i.lift j.lift
    finite := B.finite r i.lift j.lift hr
    law := B.measureLaw r i.lift j.lift hr
    opp := (i.lift.ratio j.lift).hasOppositeRepresentatives
    scalar := c.scalar i j
    domain := c.domain i j
    mero := c.mero i j
    J := (B.continuation hr hi hu i j).family (i.lift.parameter 0)
    integral := (B.continuation hr hi hu i j).family_fromIntegral _ }

/-- For root volumes, the remaining conditions for the gallery argument are
scalar identities on open sets and inversion on a single wall. -/
theorem integralSystem
    (hone : ∀ i j, (labeling S).pos i = (labeling S).pos j →
      ∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ t ∈ U, c.scalar i j t = 1)
    (hmul : ∀ i j k, (labeling S).Between i j k →
      ∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ t ∈ U,
        c.scalar i k t = c.scalar i j t * c.scalar j k ((i.lift.ratio j.lift).parameter t))
    (hwall : ∀ X Y, (labeling S).Adjacent (chamber X) (chamber Y) →
      (B.integral hr hi hu c (chamber X) (chamber Y)).Reversible
        (B.integral hr hi hu c (chamber Y) (chamber X))) :
    IntegralSystem (B.integral hr hi hu c) where
  unitary := hu
  admissible i := i.pair.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _
    (i.lift.act_irreducible hi) (i.lift.act_unitary hu)
  same i j h := ⟨B.probability r i.lift j.lift (empty_of_same h), hone i j h⟩
  compatible i j k h := ⟨B.productChart r i.lift j.lift k.lift hr
    ((i.lift.between_iff_noCancellation j.lift k.lift).mp h), hmul i j k h⟩
  wall := hwall

end RootBases

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
