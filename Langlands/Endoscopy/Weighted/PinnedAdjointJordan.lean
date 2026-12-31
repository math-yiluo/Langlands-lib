import Langlands.Endoscopy.Weighted.PinnedTorsionImage
import Langlands.Endoscopy.Weighted.PinnedGeometricCancellation
import Langlands.Endoscopy.Weighted.DiagramOrbitQuotient
import Langlands.Endoscopy.Weighted.DiagramParameterNorm
import Langlands.Endoscopy.Weighted.PinnedSourceJordan
import Langlands.Endoscopy.Weighted.PinnedJordanChart

/-! # Adjoint torsion and simple norms in the ramified comparison -/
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

/-- Compare the quotient only on the fixed cocharacters, the torsion up to
the ambient centre, and the Levi parameter on simple orbit sums. -/
structure AdjointJordan (Q : DiagramJordan D γ₀) (R₁ : A₁.FullTransfer) where
  pin : W.JordanPinning j Q A₁.shift.m
  torus : DiagramPinned.ReferenceTorus D A₁.shift.m pin.incl
  twist : (p.original J.action).TwistEquiv (M := A₁.shift.m) A₁.shift.I.maps
  quotient : ∀ z, A₁.shift.I.maps.π (A₁.shift.I.lattice.g z) ≫ torus.d.hom =
    diagramPush D.ξ (twist.source (A₁.shift.I.lattice.g z))
  central : (R₁.chart.endoscopicTorsion pin.incl)⁻¹ * MulAut.conj pin.y Q.ε ∈ Subgroup.center _
  norms : ∀ i ∈ A₁.shift.L.D.simple,
    let z := orbitSum (D := A₁.shift.L.D) A₁.shift.I.maps.θ i
    (s (twist.e.coweightEquiv.symm z)).toMul =
      R₁.read.data.e.s (Multiplicative.ofAdd (R₁.read.data.a.l z))

namespace AdjointJordan
variable {W j p s} {Q : DiagramJordan D (W.point (P.L.q j.val))} {R₁ : A₁.FullTransfer}
  (B : W.AdjointJordan j p s Q R₁) (he : (p.original J.action).ReferenceEndoscopy s)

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

private theorem conj_eq {G : Type*} [Group G] (x y : G) (h : x⁻¹ * y ∈ Subgroup.center G) :
    MulAut.conj y = MulAut.conj x := by
  have h₁ : MulAut.conj (x⁻¹ * y) = 1 := by
    ext z
    change x⁻¹ * y * z * (x⁻¹ * y)⁻¹ = z
    rw [← Subgroup.mem_center_iff.mp h z, mul_inv_cancel_right]
  rw [map_mul, map_inv, inv_mul_eq_one] at h₁
  exact h₁.symm

include B he in
theorem first : HasDiagramFirstRoots A₁.shift.I.lattice
    (R₁.chart.R.point R₁.chart.m.ε) R₁.chart.q.s := by
  apply (B.twist.coordinates C.O.tame).firstRoots R₁.chart.R he B.parameter R₁.chart.based
  intro χ
  have hd := (B.twist.quotientIso_eq_iff C.O.tame A₁.shift.I.lattice B.torus.d).mpr B.quotient
  have ha := B.pin.action
  rw [conj_eq _ _ B.central] at ha
  simp only [DiagramOriginalPinning.TwistEquiv.coordinates, hd]
  exact R₁.chart.first_root_iff B.torus ha B.pin.fixed χ

include B he in
theorem neutral_iff (i : A₁.M.datum.I) :
    R₁.chart.target.T.dualPoint R₁.chart.q.s (Multiplicative.ofAdd (A₁.M.datum.datum.coroot i)) = 1 ↔
      ∃ k, R₁.chart.target.C.MatchesRoot i k :=
  R₁.chart.target.c.neutral_iff R₁.chart.fold R₁.chart.m.roots (B.first he) i

include B he in
theorem neutral : R₁.chart.target.NeutralRoots := fun i => (B.neutral_iff he i).mp

end AdjointJordan

variable {j p s} {Q : DiagramJordan D (W.point (P.L.q j.val))}

/-- The comparison with equality of representatives implies the adjoint
comparison. Perfectness of the reference pairing recovers the torus map. -/
def JordanChart.adjoint {W : GeometricTarget J C} {Q : DiagramJordan D (W.point (P.L.q j.val))}
    {R₁ : A₁.FullTransfer} (B : W.JordanChart j p s Q R₁) : W.AdjointJordan j p s Q R₁ where
  pin := B.pin
  torus := B.torus
  twist := ⟨B.coord.e, B.coord.twist⟩
  quotient z := by
    let y := A₁.shift.I.lattice.g z
    have hu := GaloisPinningData.isSplitTorus_separableClosure D.U D.maxU.1
    apply hu.isPerfPair_latticePairing.bijective_right.injective
    apply LinearMap.ext
    intro χ
    obtain ⟨ψ, rfl⟩ := B.coord.d.surjective χ
    change latticePairing _ (B.coord.d ψ) (cocharacterLattice.congr B.torus.d (A₁.shift.I.maps.π y)) =
      latticePairing _ (B.coord.d ψ) (diagramPush D.ξ
        ((p.original J.action).coord (B.coord.e.coweightEquiv.symm y)))
    rw [B.coord.projection, B.quotient, latticePairing_congr]
    change _ = A₁.shift.m.pin.rootDatum.toLinearMap ψ _
    rw [A₁.shift.m.pin.isRootDatum.1]
  central := by
    rw [ShiftedClass.PinnedChart.endoscopicTorsion, R₁.chart.torsionImage_eq B.realization,
      B.torsion, inv_mul_cancel]
    exact Subgroup.one_mem _
  norms i _ := (congrArg Additive.toMul (B.parameter i)).trans (R₁.read.data.param _).symm

variable [Fintype X] (V₁ : AmbientIntegrals T E) (hV : P.L.NeutralConjugacy)
  (he : (p.original J.action).ReferenceEndoscopy s)
  {A₂ : ∀ y, ExponentialPosition J L S y} {R₂ : ∀ y, (A₂ y).FullTransfer}
  (B : ∀ y, W.AdjointJordan j p s Q (R₂ y))

include row hV he B in
theorem adjoint_ramified (hr : ∀ y, ¬ (A₂ y).shift.m.UnramifiedTorus) :
    (P.sums j).transferred = 0 ∧ ∀ y,
      (R₂ y).chart.multiplier (A₂ y).V₁ (R₂ y).integral ≠ 1 ∧ W.CompactCovariance hp V₁ (R₂ y) := by
  have hc := fun y => (B y).pin.chamber
  have hm := fun y => (B y).neutral he
  exact ⟨ExponentialPosition.FullTransfer.zero_of_inertia A₂ R₂ hc hr hm V₁ hV,
    fun y => ⟨(R₂ y).detects (hc y) (hr y) (hm y), W.compactCovariance hp row V₁ hV (R₂ y)⟩⟩

include row hn hV he B in
theorem adjoint_cancellation (ht : PinnedTorsionCoordinatesStatement)
    (hz : IsEmpty (W.PositionedDiagram j Q)) :
    (P.sums j).transferred = 0 ∧ ∀ y,
      (R₂ y).chart.multiplier (A₂ y).V₁ (R₂ y).integral ≠ 1 ∧ W.CompactCovariance hp V₁ (R₂ y) := by
  apply W.adjoint_ramified hp row V₁ hV he B
  intro y
  obtain ⟨_, ⟨U₁⟩⟩ := exists_sourcePlacement_at_twist hp row hn (A₂ y) (B y).pin
  exact W.ramified_of_no_position j hp hn ht U₁.place.fibre (B y).pin hz

end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
