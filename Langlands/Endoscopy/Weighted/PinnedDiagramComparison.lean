import Langlands.Endoscopy.Weighted.DiagramBarredComparison
import Langlands.Endoscopy.Weighted.PinnedDiagramCovers

/-! # Compact matching from the endoscopic root comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard DiagramOriginalDirection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
attribute [local instance] twistedLeviTopology

universe a b d e v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {T : TwistedLeviModel A U m}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramOriginalPinning
variable (E : DiagramOriginalPinning T)

/-- The signed root conditions on the reference tori, using only the
fixed inclusion on the barred centralizer. -/
def Signed (N : BasedDatum.{0,0,0}) (g : N.Y →ₗ[ℤ] E.datum.Y)
    (ν : affinePoints D.T.toGrp 𝔸) (gamma : affinePoints D.H 𝔸) : Prop := by
  classical
  let sign (α : E.datum.I) : Ω :=
    if ∃ β, ∀ y, E.datum.datum.root' α (g y) = 2 * E.datum.datum.root' β (g y)
    then -1 else 1
  let orbit (α : E.datum.I) (χ : characterLattice ((𝕋).obj D.T)) : Prop :=
    ∀ x, latticePairing _ χ (E.coord x) = diagramRootSum (D := E.datum) E.θ
      (Function.minimalPeriod E.θ.indexEquiv α) α x
  exact Set.range N.datum.root' =
    (fun α => (E.datum.datum.root' α).comp g) ''
      {α | ∃ χ, orbit α χ ∧ diagramCharacterValue χ ν = sign α} ∧
    ∀ u : affinePoints D.U.toGrp 𝔸, ∀ r,
      gamma = MulAut.conj r (affinePointsTarget D.U.toGrp D.u 𝔸 u) →
      ∀ α (χ : characterLattice ((𝕋).obj D.U)),
        orbit α (D.quotientMap ≫ χ) → diagramCharacterValue χ u ≠ sign α

end DiagramOriginalPinning

namespace Unramified.PinnedLevi.GeometricTarget
open CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology Langlands.Geometry.Building TwistedConjugacy
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] diagramTopology affineGroup PinnedField.topology
  affineSource affineTarget DiagramUnramifiedCharts.affineEndo affineFixed

variable {P : InducedRegular.{a,b,d,0,e,0} F} {V : TwistedUnit P.R.space}
  {E : TwistChart U V} {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)
  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified C.O ε} {z : Base J Q}

local notation "γ₀" => W.point (P.L.q j.val)

/-- Endoscopic root comparison at the given position. All input lattices
are those of the original group and the three groups below the covers. -/
structure RootComparison (z : Base J Q) where
  original : DiagramOriginalPinning T
  s : (firstPin Q).rootDatum.Base
  t : z.direction.secondPin.rootDatum.Base
  chamber : z.direction.IsAmbientChamber (original.refCoords Q s) t
  barred : z.direction.Barred t
  data : barred.Comparison s (original.refCoords Q s)
  signed : original.Signed barred.group.datum (barred.inclusion s (original.refCoords Q s))
    Q.coordinate.ν γ₀

variable {W j}

def RootComparison.covered (R : W.RootComparison j z) : W.CoveredDiagram j z where
  original := R.original
  s := R.s
  t := R.t
  chamber := R.chamber
  barred := R.barred
  covers := R.data.covers
  quasiSplit := R.data.quasiSplit
  rows := R.data.rows
  regular := R.signed

variable (hp : D.HasPinning) (row : W.Row j)
  (classes : DiagramMatchingClassesStatement.{a,b,d,e,0,0}) (hn : D.HasRootNorms)

include row classes hn in
theorem RootComparison.exists_matching {I : DiagramJordan D γ₀} (Z : W.PositionedDiagram j I)
    (f : RegularDiagramFibre C.O γ₀) (R : W.RootComparison j Z.base) :
    ∃ S : Z.Matching hp, S.charts = R.covered.roots.charts :=
  R.covered.exists_matching hp row classes hn Z f

variable (W j)

include row classes hn in
/-- The comparison at a single suitable position on the unramified
branch suffices. The covers are chosen after the comparison. -/
theorem compact_of_comparison (ht : TorsionCoordinatesStatement) (hc : IsCompactElement γ₀)
    (compare : ∀ (f : RegularDiagramFibre C.O γ₀) (I : DiagramJordan D γ₀),
      (C.O.diagramLocus γ₀).Nonempty → (C.O.diagramLocus I.ε).Nonempty →
      ¬ I.RamifiedClass f (W.rational _) → Nonempty (W.PositionedDiagram j I) →
      ∃ Z : W.PositionedDiagram j I, Nonempty (W.RootComparison j Z.base)) :
    (C.O.diagramLocus γ₀ = ∅ ∧ W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧
      IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0) ∨
    ∃ (f : RegularDiagramFibre C.O γ₀) (I : DiagramJordan D γ₀),
      (C.O.diagramLocus γ₀).Nonempty ∧ (C.O.diagramLocus I.ε).Nonempty ∧
      (I.RamifiedClass f (W.rational _) ∨
        ∃ (Z : W.PositionedDiagram j I) (R : W.RootComparison j Z.base)
          (S : Z.Matching hp), S.charts = R.covered.roots.charts) := by
  rcases W.compact_diagram j hp row ht hn hc with empty | ⟨f, I, he, hi, pos⟩
  · exact .inl empty
  refine .inr ⟨f, I, he, hi, ?_⟩
  by_cases hr : I.RamifiedClass f (W.rational _)
  · exact .inl hr
  obtain ⟨Z, ⟨R⟩⟩ := compare f I he hi hr (pos.resolve_left hr)
  exact .inr ⟨Z, R, R.exists_matching hp row classes hn Z f⟩

end Unramified.PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted
