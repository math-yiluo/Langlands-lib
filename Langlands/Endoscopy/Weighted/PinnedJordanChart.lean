import Langlands.Endoscopy.Weighted.PinnedFullRamification
import Langlands.Endoscopy.Weighted.PinnedCentralizerCut
import Langlands.Endoscopy.Weighted.DiagramOrbitCoordinates

/-! # Neutrality of the Levi roots from geometric torus coordinates -/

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

variable {n : ℕ} {X : Type u}
  {S : SurvivingClasses P j (fun _ : Fin n => X)} {y : Fin n}
  {A₁ : ExponentialPosition J L S y}
  (s : (p.original J.action).datum.Y →+ Additive ℂˣ)

/-- Place the finite splitting chart in the ordinary centralizer of the
Jordan torsion point. Match both torus maps with the reference diagram. -/
structure JordanChart (Q : DiagramJordan D γ₀) (R₁ : A₁.FullTransfer) where
  pin : W.JordanPinning j Q A₁.shift.m
  torus : DiagramPinned.ReferenceTorus D A₁.shift.m pin.incl
  realization : R₁.chart.FirstRealization
  torsion : baseChangeCoeffEquiv F (SeparableClosure F) D.H
    (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map
      (A₁.shift.m.pin.inclusion ≫ pin.incl)) (R₁.chart.torsionPoint realization)) =
      MulAut.conj pin.y Q.ε
  coord : (p.original J.action).OrbitCoordinates A₁.shift.I.maps
  quotient : ∀ χ, coord.d χ = characterLattice.congr torus.d χ
  parameter : coord.Parameters s R₁.chart.q.s

namespace JordanChart
variable {W j p s} {Q : DiagramJordan D (W.point (P.L.q j.val))} {R₁ : A₁.FullTransfer}
  (B : W.JordanChart j p s Q R₁)
  (he : (p.original J.action).ReferenceEndoscopy s)

include B he in
theorem first : HasDiagramFirstRoots A₁.shift.I.lattice
    (R₁.chart.R.point R₁.chart.m.ε) R₁.chart.q.s := by
  apply B.coord.firstRoots R₁.chart.R he B.parameter R₁.chart.based
  intro χ
  rw [B.quotient, ← R₁.chart.torsionValue_one B.realization]
  exact B.torus.root_iff B.pin.action _ B.torsion B.pin.fixed χ

include B he in
theorem neutral_iff (i : A₁.M.datum.I) :
    R₁.chart.target.T.dualPoint R₁.chart.q.s (Multiplicative.ofAdd (A₁.M.datum.datum.coroot i)) = 1 ↔
      ∃ k, R₁.chart.target.C.MatchesRoot i k :=
  R₁.chart.target.c.neutral_iff R₁.chart.fold R₁.chart.m.roots (B.first he) i

include B he in
theorem neutral : R₁.chart.target.NeutralRoots := fun i => (B.neutral_iff he i).mp

end JordanChart
end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
