import Langlands.Endoscopy.Weighted.DiagramParabolicCover
import Langlands.Endoscopy.Weighted.PinnedDiagramPairs

/-! # Matching from the pinned root data of the compact diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

namespace GeometricTarget
open CentralProjection Nonstandard RationalLie

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)

open DiagramOriginalDirection
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

variable {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified C.O ε} {z : Base J Q}

/-- The pinned root data over a chosen ambient centralizer, together with the
original Borel and the group-side regularity tests. -/
structure BarredRoots (z : Base J Q) where
  s : (firstPin Q).rootDatum.Base
  t : z.direction.secondPin.rootDatum.Base
  barred : z.direction.Barred t
  c : DiagramPinned F Ω
  h : DiagramPinned F Ω
  b₀ : DiagramPinned F Ω
  v₀ : DiagramPinned F Ω
  lie : DiagramLieData (sourcePinned Q s) c h b₀ barred.group
  coord : lie.D.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj D.T)
  action : ∀ x, coord (diagramTwist (D := lie.D) lie.T.θ x) =
    diagramPush ((𝔹).map D.α.asIso.hom) (coord x)
  fixed : ∀ u : barred.group.datum.Y, (actualReference Q s coord lie.T.θ action).fixed Q
    (barred.comparison.e.coweightEquiv u) = lie.C.g u
  projection : (actualReference Q s coord lie.T.θ action).projection = lie.T.π
  borel : DiagramOriginalBorel T (actualReference Q s coord lie.T.θ action)
  cover : DiagramParabolicCover lie v₀
  quasiSplit : IsQuasiSplit h.group
  regular : DiagramReferenceRegular lie (actualReference Q s coord lie.T.θ action)
    Q.coordinate.ν (W.point (P.L.q j.val))

local notation "γ₀" => W.point (P.L.q j.val)

variable {W j}

/-- Obtain the chamber, second quasi-split cover and covering root table
for the same choice of the two actual connected centralizers. -/
def BarredRoots.charts (R : W.BarredRoots j z) : W.BarredCharts j z :=
  BarredCharts.ofQuasiSplit W j R.barred R.lie R.coord R.action R.fixed R.projection
    R.borel (R.cover.lift R.projection R.regular) R.quasiSplit R.regular

variable (hp : D.HasPinning) (row : W.Row j)
  (classes : DiagramMatchingClassesStatement.{a,b,d,e,0,0}) (hn : D.HasRootNorms)

include row classes hn in
theorem BarredRoots.exists_matching {I : DiagramJordan D γ₀} (Z : W.PositionedDiagram j I)
    (f : RegularDiagramFibre C.O γ₀) (R : W.BarredRoots j Z.base) :
    ∃ S : Z.Matching hp, S.charts = R.charts :=
  Z.exists_matching hp row classes hn f R.charts

variable (W j)

include row classes hn in
/-- Only the nonempty unramified branch needs root data. One can choose
an integral representative and a position suited to those data. -/
theorem compact_matching (ht : TorsionCoordinatesStatement) (hc : IsCompactElement γ₀)
    (roots : ∀ (f : RegularDiagramFibre C.O γ₀) (I : DiagramJordan D γ₀),
      (C.O.diagramLocus γ₀).Nonempty → (C.O.diagramLocus I.ε).Nonempty →
      ¬ I.RamifiedClass f (W.rational _) → Nonempty (W.PositionedDiagram j I) →
      ∃ Z : W.PositionedDiagram j I, Nonempty (W.BarredRoots j Z.base)) :
    (C.O.diagramLocus γ₀ = ∅ ∧ W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧
      IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0) ∨
    ∃ (f : RegularDiagramFibre C.O γ₀) (I : DiagramJordan D γ₀),
      (C.O.diagramLocus γ₀).Nonempty ∧ (C.O.diagramLocus I.ε).Nonempty ∧
      (I.RamifiedClass f (W.rational _) ∨
        ∃ (Z : W.PositionedDiagram j I) (R : W.BarredRoots j Z.base)
          (S : Z.Matching hp), S.charts = R.charts) := by
  rcases W.compact_diagram j hp row ht hn hc with empty | ⟨f, I, he, hi, pos⟩
  · exact .inl empty
  refine .inr ⟨f, I, he, hi, ?_⟩
  by_cases hr : I.RamifiedClass f (W.rational _)
  · exact .inl hr
  obtain ⟨Z, ⟨R⟩⟩ := roots f I he hi hr (pos.resolve_left hr)
  exact .inr ⟨Z, R, R.exists_matching hp row classes hn Z f⟩

end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
