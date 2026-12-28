import Langlands.Endoscopy.Weighted.CoverClassOrders
import Langlands.Endoscopy.Weighted.PinnedStandardFamily

/-! # The pinned twist average in compact torus orders -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie CentralProjection SimultaneousTransfer Nonstandard
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v e a b d s u l z a' b' i' j' k

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {p : ℕ} {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular}
  {C : CompactLieData.{0,u,l,z,a',b',i',j',k} U p}

namespace PinnedStandardFamily
variable (A : PinnedStandardFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k} P j C)

/-- One refined class, its two algebraic stabilizers and the central product
of the chosen covering model. -/
structure TwistTori (y : Fin A.n) where
  c : (A.position y).shifted.Index
  red : CoverReduction ((A.position y).Cv.πD ≫ (A.position y).Cv.d)
    (A.position y).C.model (A.position y).torus.S
  power : red.PowerData
  lower : StabilizerTorus (((A.position y).shifted.geometry A.W.ω 1).chart c.1).Y
  upper : StabilizerTorus ((A.position y).shifted.representatives.image c)

namespace TwistTori
variable {A} {y : Fin A.n}

/-- The class and both algebraic representatives can always be chosen. -/
theorem exists_at (c : (A.position y).shifted.Index) : ∃ B : A.TwistTori y, B.c = c := by
  obtain ⟨R,⟨hR⟩⟩ := (A.position y).torus.power_reduction
  let W := (A.position y).shifted.representatives
  have hr : RegularTorus (W.image c) := ⟨W.regular c, (W.toral c).2⟩
  exact ⟨⟨c,R,hR,StabilizerTorus.ofRegular
    (((A.position y).shifted.geometry A.W.ω 1).chart c.1).regular,
    StabilizerTorus.ofRegular hr⟩, rfl⟩

instance (A : PinnedStandardFamily.{v,e,a,b,d,s,u,l,z,a',b',i',j',k} P j C) (y : Fin A.n) :
    Nonempty (A.TwistTori y) := by
  let D := A.position y
  obtain ⟨x,_⟩ := D.row.reps.covers _ D.shift.base_mem
  let c : D.shifted.Index := ⟨x, Quotient.mk _ ⟨D.row.x x, 1, one_smul _ _⟩⟩
  exact ⟨(exists_at (A := A) (y := y) c).choose⟩

variable (B : A.TwistTori y)

def centerOrder : ℕ := LieSumData.compactOrder B.red.centerTorus B.red.torus

theorem centerOrder_pos : 0 < B.centerOrder :=
  LieSumData.compactOrder_pos B.red.torus

theorem ratio : A.ratio y = (B.centerOrder : ℝ≥0) * B.upper.order / B.lower.order := by
  let R := ((A.position y).shifted.geometry A.W.ω 1).chart B.c.1
  rw [PinnedStandardFamily.ratio, ← (A.transfer y).classRatio_eq A.W B.c.1]
  exact R.classMass_orders (A.W.arrangement (A.position y).L) B.power B.c.2 B.lower B.upper

/-- The quotient measure contributes the reciprocal of the compact mass. -/
def weight : ℂ := (B.lower.order : ℂ) / ((B.centerOrder : ℂ) * B.upper.order)

theorem weight_eq : B.weight = (A.ratio y : ℂ)⁻¹ := by
  rw [weight, B.ratio]
  push_cast
  rw [inv_div]

theorem independent (B' : A.TwistTori y) : B.weight = B'.weight :=
  B.weight_eq.trans B'.weight_eq.symm

end TwistTori

theorem coefficient_orders (T : ∀ y, A.TwistTori y) :
    A.coefficient = (A.n : ℂ)⁻¹ * ∑ y, (T y).weight := by
  simp only [coefficient, TwistTori.weight_eq]

theorem transferred_orders (T : ∀ y, A.TwistTori y) :
    (P.sums j).transferred = ((A.n : ℂ)⁻¹ * ∑ y, (T y).weight) * C.ordinary := by
  rw [A.transferred, A.coefficient_orders T]

end PinnedStandardFamily
end Unramified
end Langlands.Endoscopy.Weighted
