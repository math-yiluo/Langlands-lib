import Langlands.Endoscopy.Weighted.PinnedGeometricJordan
import Langlands.Endoscopy.Weighted.PinnedContributingTransfer
import Langlands.Endoscopy.Weighted.PinnedShiftInertia

/-! # Compact character and cancellation at geometric Jordan points -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular) (hp : D.HasPinning)
  (row : W.Row j) (hn : D.HasRootNorms) (p : DiagramOriginalPosition T)
local notation "γ₀" => W.point (P.L.q j.val)
open Nonstandard GeometricLie DiagramOriginalDirection
open MulAction StableOrbit LocalDuality
open scoped GeometricLie GroupScheme.Lie.FieldLie RationalLie
set_option synthInstance.maxHeartbeats 200000

variable {j} {n : ℕ} {X : Type u} [Fintype X] {S : SurvivingClasses P j (fun _ : Fin n => X)}
  (V₁ : AmbientIntegrals T E) (hV : P.L.NeutralConjugacy)
  {y : Fin n} {A₁ : ExponentialPosition J L S y} (R₁ : A₁.FullTransfer)

/-- The integral action on rational orbit representatives scales both factors
by one character. The initial diagram and transporter can vary independently
on the two sides of the permutation. -/
def CompactCovariance : Prop :=
  ∀ z : A₁.N.integralPoints A₁.H₁, ∃ e : Equiv.Perm A₁.shifted.Index, ∀ c,
    z.val • A₁.V₁.differential (A₁.shifted.point c) ∈
      orbit A₁.V₁.rationalImage (A₁.V₁.differential (A₁.shifted.point (e c))) ∧
    R₁.factor (e c) = (R₁.chart.multiplier A₁.V₁ R₁.integral z : ℂ) * R₁.factor c ∧
    ∀ (δ δ' : C.O.diagramLocus γ₀) (a a' : P.M),
      P.L.P.conj a (W.leviPoint j hp δ) = S.source ⟨y,c.1⟩ →
      P.L.P.conj a' (W.leviPoint j hp δ') = S.source ⟨y,(e c).1⟩ →
      W.weighted hp S V₁ A₁ δ' a' (e c) = (R₁.chart.multiplier A₁.V₁ R₁.integral z : ℂ) *
        W.weighted hp S V₁ A₁ δ a c

include row hV in
theorem compactCovariance : W.CompactCovariance hp V₁ R₁ := by
  intro z
  obtain ⟨e, he⟩ := R₁.permutes V₁ hV z
  refine ⟨e, fun c => ⟨(he c).1, (he c).2.1, ?_⟩⟩
  intro δ δ' a a' ha ha'
  exact (W.weighted_eq hp row S V₁ hV A₁ δ' a' (e c) ha').trans <|
    (he c).2.2.trans (congrArg (_ * ·) (W.weighted_eq hp row S V₁ hV A₁ δ a c ha).symm)

variable {p} {s : (p.original J.action).datum.Y →+ Additive ℂˣ}
  {Q : DiagramJordan D (W.point (P.L.q j.val))} (he : (p.original J.action).ReferenceEndoscopy s)
  (hs : DiagramTwistedSupportStatement)
  {A₂ : ∀ y, ExponentialPosition J L S y} {R₂ : ∀ y, (A₂ y).FullTransfer}
  (B : ∀ y, W.GeometricJordan j p s Q (R₂ y))

include row hV he hs B in
/-- The geometric centralizer comparison implies the ramified transformation
and vanishing for the entire row. -/
theorem geometric_ramified (hr : ∀ y, ¬ (A₂ y).shift.m.UnramifiedTorus) :
    (P.sums j).transferred = 0 ∧ ∀ y,
      (R₂ y).chart.multiplier (A₂ y).V₁ (R₂ y).integral ≠ 1 ∧ W.CompactCovariance hp V₁ (R₂ y) := by
  have hc := fun y => (B y).pin.chamber
  have hm := fun y => (B y).neutral he hs
  exact ⟨ExponentialPosition.FullTransfer.zero_of_inertia A₂ R₂ hc hr hm V₁ hV,
    fun y => ⟨(R₂ y).detects (hc y) (hr y) (hm y), W.compactCovariance hp row V₁ hV (R₂ y)⟩⟩

include row hn hV he hs B in
/-- If an integral position is impossible, every summand family has a
nontrivial compact character and the transferred sum vanishes. -/
theorem geometric_cancellation (ht : PinnedTorsionCoordinatesStatement)
    (hz : IsEmpty (W.PositionedDiagram j Q)) :
    (P.sums j).transferred = 0 ∧ ∀ y,
      (R₂ y).chart.multiplier (A₂ y).V₁ (R₂ y).integral ≠ 1 ∧ W.CompactCovariance hp V₁ (R₂ y) :=
  W.geometric_ramified hp row V₁ hV he hs B fun y =>
    W.ramified_of_no_position j hp hn ht (B y).place.fibre (B y).pin hz

end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
