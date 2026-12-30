import Langlands.Endoscopy.Weighted.DiagramIntegralSupport
import Langlands.Endoscopy.Weighted.PinnedFullContribution
import Langlands.Endoscopy.Weighted.PinnedFullSupport

/-! # Pinned diagrams at a regular argument with arbitrary positive torus mass -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped ValuativeRel CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
attribute [local instance] affineSource affineTarget affineEndo affineFixed

universe v e a b d s
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {P : InducedRegular.{a,b,d,0,e,0} F}
  {j : P.L.rows.regular}

/-- Pinning, point and rational diagram test on the singleton row after
rescaling the original connected stabilizer measures. -/
structure PinnedArgument (P : InducedRegular.{a,b,d,0,e,0} F) (j : P.L.rows.regular) where
  D : DiagramReference F
  G : GroupScheme (Spec (CommRingCat.of F))
  [affG : IsAffineHom G.X.hom]
  X : Type v
  B : TwistedSpace (rationalPoints G) X
  U : TwistedUnit B
  m : D.G ⟶ G
  V : TwistedUnit P.R.space
  T : TwistedLeviModel B U m
  E : TwistChart U V
  W : PositiveAmbient j T E
  J : PinnedLevi T W.chart
  K : PinnedField T
  C : PinnedLevi.Correction K
  L : PinnedLevi.GeometricTarget J C
  row : L.Row (P.dividedIndex j W.volume W.volume_pos)
  neutral : P.L.NeutralConjugacy
  pin : D.HasPinning
  norms : D.HasRootNorms

namespace PinnedArgument
attribute [instance] affG
variable (A : PinnedArgument.{v,e,a,b,d} P j)

abbrev q := P.dividedIndex j A.W.volume A.W.volume_pos
abbrev point := A.L.point (P.L.q j.val)

def Supported : Prop := IntegralSupport A.C.Z A.point

/-- A family of covering rows is needed here only when a torsion
diagram exists but none admits integral positioning for this decomposition. -/
def Inertia : Prop :=
  ∀ I : DiagramJordan A.D A.point, (A.C.O.diagramLocus I.ε).Nonempty →
    IsEmpty (A.L.PositionedDiagram A.q I) → Nonempty (A.L.InertiaFamily.{a,b,d,e,v,s} A.q I)

/-- The integral support test gives a position for the selected decomposition. -/
theorem position (h : A.Supported) (T : RegularDiagramFibre A.C.O A.point)
    (I : DiagramJordan A.D A.point) : Nonempty (A.L.PositionedDiagram A.q I) := by
  obtain ⟨R⟩ := IntegralSupport.representative h (A.L.rational _) T A.pin I
  have hG := (A.D.bounds_of_norms A.T A.norms).1
  obtain ⟨U⟩ := diagramUnramifiedStatement (D := A.D) hG A.pin.fixedRegularDirection A.C.O R.J.ε
    R.unit R.J.torsion (R.J.rational_part R.rational)
  obtain ⟨z⟩ := (A.L.frames A.pin).exists_base U diagramLeviRealization hG
  exact ⟨R, U, z⟩

theorem supported_iff (T : RegularDiagramFibre A.C.O A.point) :
    A.Supported ↔ ∃ I : DiagramJordan A.D A.point, Nonempty (A.L.PositionedDiagram A.q I) := by
  constructor
  · intro h
    let I := Exists.choose (show IntegralSupport A.C.Z A.point from h)
    exact ⟨I, A.position h T I⟩
  · rintro ⟨_, ⟨Z⟩⟩
    exact IntegralSupport.of_representative Z.representative

/-- The specific transfers in the inertia family use the normalized
measures, so their ambient chart gives full twists for the original argument. -/
def twists {I : DiagramJordan A.D A.point} (H : A.L.InertiaFamily.{a,b,d,e,v,s} A.q I) :
    FullTwists.{v,e,a,b,d,s} P j :=
  { D := A.D, G := A.G, X := A.X, B := A.B, U := A.U, m := A.m, V := A.V,
    T := A.T, E := A.E, W := A.W, I := A.J, K := A.K, neutral := A.neutral,
    n := H.n, J := H.X, classes := H.finite, S := H.S, position := H.A₁, transfer := H.R₁ }

theorem ramified (ht : PinnedTorsionCoordinatesStatement) (h : ¬ A.Supported)
    (T : RegularDiagramFibre A.C.O A.point) {I : DiagramJordan A.D A.point}
    (H : A.L.InertiaFamily.{a,b,d,e,v,s} A.q I) : Nonempty (A.twists H).Ramified := by
  have hz : IsEmpty (A.L.PositionedDiagram A.q I) :=
    not_nonempty_iff.mp fun hI => h ((A.supported_iff T).mpr ⟨I, hI⟩)
  exact ⟨fun y => (H.pin y).chamber, H.split,
    fun y => A.L.ramified_of_no_position A.q A.pin A.norms ht T (H.pin y) hz, H.roots⟩

/-- An actual hit on the unit supplies compactness and a nonempty torsion
locus. Failure of the integral test then forces ramification. -/
theorem exclusion (ht : PinnedTorsionCoordinatesStatement) (H : A.Inertia.{v,e,a,b,d,s})
    (h : ¬ A.Supported) : FullExclusion.{v,e,a,b,d,s} P j := by
  intro i k hk g hg
  have hx := A.L.pair k (P.L.p i) (P.L.q j.val) hk
  have hc : IsCompactElement A.point := by
    by_contra hn
    exact (A.L.noncompact A.q hn).1 (P.L.p i) hx g hg
  obtain ⟨T⟩ := A.L.regular (P.L.q j.val) ⟨k, P.L.p i, hk⟩
  obtain ⟨I⟩ := (diagramJordan A.C.Z A.point (A.L.rational _) hc T.endoscopic).1
  have hε : (A.C.O.diagramLocus I.ε).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    have h₀ := (A.L.no_torsion_diagram A.q A.pin A.row I he).2.2.1
    exact Set.nonempty_iff_ne_empty.mp ⟨_, A.row.complete (P.L.p i) hx⟩ h₀
  have hz : IsEmpty (A.L.PositionedDiagram A.q I) :=
    not_nonempty_iff.mp fun hI => h ((A.supported_iff T).mpr ⟨I, hI⟩)
  obtain ⟨B⟩ := H I hε hz
  exact ⟨A.twists B, A.ramified ht h T B⟩

end PinnedArgument
end Langlands.Endoscopy.Weighted.Unramified
