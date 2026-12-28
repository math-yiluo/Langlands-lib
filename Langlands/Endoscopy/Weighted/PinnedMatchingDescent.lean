import Langlands.Endoscopy.Weighted.DiagramMatchingClassesProof
import Langlands.Endoscopy.Weighted.DiagramOriginalPosition
import Langlands.Endoscopy.Weighted.PinnedTranslatedWeights
import Langlands.Endoscopy.Weighted.PinnedDiagramSurvival

/-! # Descent of the rational matching locus from the original pinned data -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w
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
local notation "Δ₀" => C.O.diagramLocus (W.point (P.L.q j.val))

/-- The integral diagram, root comparison and rational matching family
with their common initial pinning and centralizer data. -/
structure MatchingDescent (I : DiagramJordan D γ₀) where
  position : W.PositionedDiagram j I
  comparison : W.RootComparison j position.base
  original : comparison.original = p.original J.action
  matching : position.Matching hp
  charts : matching.charts = comparison.covered.roots.charts

include row hp in
/-- No compactness or initial diagram is needed for the empty case. -/
theorem empty_matching (h : Δ₀ = ∅) :
    W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧ IsEmpty (P.Rep j) ∧
      P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0 := by
  have h' := (W.diagram_empty_iff j hp row).mp h
  exact ⟨(W.locus j row).symm.trans h', h', GeometricLevi.zero_of_empty j h'⟩

variable (hf : DiagramPinnedFormStatement) (hs : DiagramTwistedSupportStatement)
  {s : (p.original J.action).datum.Y →+ Additive ℂˣ}
  (he : (p.original J.action).ReferenceEndoscopy s)
  (hr : (p.original J.action).AmbientRegular (W.point (P.L.q j.val)))

include row hn hf hs he hr in
/-- At every integral position, construct the two centralizer root tests,
the descended data and both families of rational pairs. -/
theorem descent_at_position {I : DiagramJordan D γ₀} (Z : W.PositionedDiagram j I)
    (f : RegularDiagramFibre C.O γ₀) :
    ∃ R : W.MatchingDescent j hp p I, R.position = Z := by
  have tests := Z.base.tests (p.original J.action) (p.lift J.action) hs he
    (hr.toral (p.lift J.action))
  obtain ⟨t, B, ch, ⟨S⟩, reg⟩ := tests.exists_subsystem hf
  let R := W.comparisonOfSubsystem j Z.base (p.original J.action) S ch reg
  obtain ⟨M, hM⟩ := R.exists_matching hp row diagramMatchingClasses hn Z f
  exact ⟨⟨Z, R, rfl, M, hM⟩, rfl⟩

include row hn hf hs he hr in
/-- Split off noncompact and empty loci. In the remaining compact case
produce a torsion diagram, with full descent whenever an integral position exists. -/
theorem matching_descent (ht : TorsionCoordinatesStatement) :
    (¬ IsCompactElement γ₀ ∧
      (∀ δ : Δ₀, ∀ g, P.R.space.conj g (W.rowEquiv j hp row δ).val ∉ P.R.coset) ∧
      (∀ k, (P.sums j).integral k = 0) ∧ (P.sums j).transferred = 0) ∨
    (Δ₀ = ∅ ∧ W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧
      IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0) ∨
    (IsCompactElement γ₀ ∧
      ∃ (f : RegularDiagramFibre C.O γ₀) (I : DiagramJordan D γ₀),
        (Δ₀).Nonempty ∧ (C.O.diagramLocus I.ε).Nonempty ∧
        ((I.RamifiedClass f (W.rational _) ∧ IsEmpty (W.PositionedDiagram j I)) ∨
          Nonempty (W.MatchingDescent j hp p I))) := by
  by_cases hc : IsCompactElement γ₀
  · right
    obtain h | ⟨f, I, h₁, h₂, h₃⟩ := W.compact_diagram j hp row ht hn hc
    · exact .inl h
    refine .inr ⟨hc, f, I, h₁, h₂, ?_⟩
    by_cases hz : Nonempty (W.PositionedDiagram j I)
    · obtain ⟨Z⟩ := hz
      obtain ⟨R, -⟩ := W.descent_at_position j hp row hn p hf hs he hr Z f
      exact .inr ⟨R⟩
    exact .inl ⟨h₃.resolve_right hz, not_nonempty_iff.mp hz⟩
  exact .inl ⟨hc, W.noncompact_diagram j hp row hc⟩

end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
