import Langlands.Endoscopy.Weighted.PinnedSourceLevi
import Langlands.Endoscopy.Weighted.PinnedGeometricCancellation
import Langlands.Endoscopy.Weighted.DiagramOrbitQuotient
import Langlands.Endoscopy.Weighted.DiagramParameterNorm

/-! # Ramified cancellation from the source and lower Levi tori -/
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

open DiagramParameter RealTorusSpace
variable {n : ℕ} {X : Type u} {S : SurvivingClasses P j (fun _ : Fin n => X)}
  {y : Fin n} {A₁ : ExponentialPosition J L S y}
  (s : (p.original J.action).datum.Y →+ Additive ℂˣ)

local notation "Ω" => SeparableClosure F

/-- Place a single source representative in a matching frame. Compare the
actual Levi torus and the quotient torus there, and compare the parameter
on the simple orbit sums. -/
structure LeviJordan (Q : DiagramJordan D γ₀) (R₁ : A₁.FullTransfer) where
  pin : W.JordanPinning j Q A₁.shift.m
  x : X
  source : SourcePlacement hp row A₁ pin x
  twist : (p.original J.action).TwistEquiv (M := A₁.shift.m) A₁.shift.I.maps
  levi : source.LeviTorus hn (twist.coordinates C.O.tame)
  quotient : ∀ z, A₁.shift.I.maps.π (A₁.shift.I.lattice.g z) ≫ source.place.torus.reference.d.hom =
    diagramPush D.ξ (twist.source (A₁.shift.I.lattice.g z))
  norms : ∀ i ∈ A₁.shift.L.D.simple,
    let z := orbitSum (D := A₁.shift.L.D) A₁.shift.I.maps.θ i
    (s (twist.e.coweightEquiv.symm z)).toMul =
      R₁.read.data.e.s (Multiplicative.ofAdd (R₁.read.data.a.l z))

namespace LeviJordan
variable {W j hp row hn p s} {Q : DiagramJordan D (W.point (P.L.q j.val))} {R₁ : A₁.FullTransfer}
  (B : W.LeviJordan j hp row hn p s Q R₁) (he : (p.original J.action).ReferenceEndoscopy s)
  (hs : DiagramTwistedSupportStatement)

theorem quotient_char (χ : A₁.shift.m.datum.X) :
    (B.twist.coordinates C.O.tame).d χ = characterLattice.congr B.source.place.torus.reference.d χ := by
  have hd := (B.twist.quotientIso_eq_iff C.O.tame A₁.shift.I.lattice
    B.source.place.torus.reference.d).mpr B.quotient
  simp only [DiagramOriginalPinning.TwistEquiv.coordinates, hd]
  rfl

theorem parameter : (B.twist.coordinates C.O.tame).Parameters s R₁.chart.q.s := by
  let t := s.comp B.twist.e.coweightEquiv.symm.toAddMonoidHom
  obtain ⟨α, u, hα, hu⟩ :=
    (norm_iff (D := A₁.shift.L.D) A₁.shift.I.maps.θ t R₁.chart.q.s R₁.chart.based).mp
      (fun i hi => Additive.toMul.injective ((B.norms i hi).trans (R₁.read.data.param _)))
  intro i
  let z := orbitSum (D := A₁.shift.L.D) A₁.shift.I.maps.θ i
  change t z = R₁.chart.q.s z
  rw [hu z, hα z (orbitSum_mem _ i), show diagramTwist (D := A₁.shift.L.D)
    A₁.shift.I.maps.θ z = z from orbitSum_fixed _ i, sub_self, zero_add, zero_add]

include he in
theorem first : HasDiagramFirstRoots A₁.shift.I.lattice B.source.place.torus.values R₁.chart.q.s := by
  apply (B.twist.coordinates C.O.tame).firstRoots (R₁.chart.R.inflate Ω R₁.chart.m.split)
    he B.parameter R₁.chart.based
  intro χ
  rw [B.quotient_char]
  exact B.source.place.torus.root_iff χ

include B he hs in
/-- The witness for each individual neutral Levi root suffices. -/
theorem neutral : R₁.chart.target.NeutralRoots := by
  intro i hi
  exact R₁.chart.target.c.matched_of_signed R₁.chart.fold (B.first he) i
    (B.source.signedLevi hn _ B.levi (p.lift J.action) hs B.quotient_char i) hi

end LeviJordan

variable {j hp row hn p s} {Q : DiagramJordan D (W.point (P.L.q j.val))}
  [Fintype X] (V₁ : AmbientIntegrals T E) (hV : P.L.NeutralConjugacy)
  (he : (p.original J.action).ReferenceEndoscopy s) (hs : DiagramTwistedSupportStatement)
  {A₂ : ∀ y, ExponentialPosition J L S y} {R₂ : ∀ y, (A₂ y).FullTransfer}
  (B : ∀ y, W.LeviJordan j hp row hn p s Q (R₂ y))

include hV he hs B in
theorem levi_ramified (hr : ∀ y, ¬ (A₂ y).shift.m.UnramifiedTorus) :
    (P.sums j).transferred = 0 ∧ ∀ y,
      (R₂ y).chart.multiplier (A₂ y).V₁ (R₂ y).integral ≠ 1 ∧ W.CompactCovariance hp V₁ (R₂ y) := by
  have hc := fun y => (B y).pin.chamber
  have hm := fun y => (B y).neutral he hs
  exact ⟨ExponentialPosition.FullTransfer.zero_of_inertia A₂ R₂ hc hr hm V₁ hV,
    fun y => ⟨(R₂ y).detects (hc y) (hr y) (hm y), W.compactCovariance hp row V₁ hV (R₂ y)⟩⟩

include hV he hs B in
theorem levi_cancellation (ht : PinnedTorsionCoordinatesStatement)
    (hz : IsEmpty (W.PositionedDiagram j Q)) :
    (P.sums j).transferred = 0 ∧ ∀ y,
      (R₂ y).chart.multiplier (A₂ y).V₁ (R₂ y).integral ≠ 1 ∧ W.CompactCovariance hp V₁ (R₂ y) :=
  W.levi_ramified V₁ hV he hs B fun y =>
    W.ramified_of_no_position j hp hn ht (B y).source.place.fibre (B y).pin hz

end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
