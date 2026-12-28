import Langlands.Endoscopy.Weighted.DiagramFixedTransport
import Langlands.Endoscopy.Weighted.DiagramNeutralForm

/-! # Root tests on the two centralizers of an unramified diagram -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalDuality Nonstandard CentralProjection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
attribute [local instance] twistedLeviTopology
open GaloisPointComparison DiagramReferenceCoordinates

universe v w z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {iM : D.G ⟶ G} {T : TwistedLeviModel A U iM}
  {H : Type z} [Group H] [TopologicalSpace H] {r : rationalPoints G →* H} {j : Y → H}
  {Q : DiagramUnramified O ε} {P : CentralizerPoint T r j}
local notation "Ω" => SeparableClosure F

local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace DiagramOriginalPinning

/-- The signed conditions pass to any coordinates obtained by a root datum isomorphism. -/
theorem signed_reindex (E : DiagramOriginalPinning T) {N N' : BasedDatum.{0,0,0}}
    (e : RootPairing.Equiv N.datum N'.datum) {g : N.Y →ₗ[ℤ] E.datum.Y}
    {ν : affinePoints D.T.toGrp (CommAlgCat.of F (SeparableClosure F))}
    {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (h : E.Signed N g ν gamma) :
    E.Signed N' (g.comp e.coweightEquiv.toLinearMap) ν gamma := by
  have half (α : E.datum.I) :
      (∃ β, ∀ y, E.datum.datum.root' α ((g.comp e.coweightEquiv.toLinearMap) y) =
        2 * E.datum.datum.root' β ((g.comp e.coweightEquiv.toLinearMap) y)) ↔
      ∃ β, ∀ y, E.datum.datum.root' α (g y) = 2 * E.datum.datum.root' β (g y) := by
    apply exists_congr
    intro β
    exact (e.coweightEquiv.surjective.forall
      (p := fun y => E.datum.datum.root' α (g y) = 2 * E.datum.datum.root' β (g y))).symm
  classical
  have sign (α : E.datum.I) :
      (if ∃ β, ∀ y, E.datum.datum.root' α ((g.comp e.coweightEquiv.toLinearMap) y) =
        2 * E.datum.datum.root' β ((g.comp e.coweightEquiv.toLinearMap) y)
       then (-1 : Ω) else 1) =
      (if ∃ β, ∀ y, E.datum.datum.root' α (g y) = 2 * E.datum.datum.root' β (g y)
       then (-1 : Ω) else 1) := if_congr (half α) rfl rfl
  unfold Signed at h ⊢
  dsimp only
  simp only [sign]
  exact ⟨DiagramFixedLattice.range_reindex (D := E.datum) (G := N) (H := N') e g _ h.1, h.2⟩

end DiagramOriginalPinning

namespace DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient

variable (V : DiagramOriginalDirection Q P) (E : DiagramOriginalPinning T)

private abbrev initBase (Q : DiagramUnramified O ε) := (firstPin Q).base
local notation "s₀" => initBase Q
local notation "C₀" => E.refCoords Q (s₀)
local notation "N₀" => DiagramPinned.datum (V.targetPinned V.secondPin.base)

/-- Fixed and quotient lattices before any change of chamber or inner twist. -/
def initialLattice : DiagramFixedLattice E.datum (sourcePinned Q (s₀)).datum (N₀) :=
  let c := Classical.choice (diagramUnramifiedCoordinates Q (C₀))
  { θ := E.θ
    based := E.based
    n := c.n
    π := (C₀).projection
    quotient := c.quotient
    g := (C₀).fixed Q
    inj := c.injective
    fixed := c.image }

/-- The orbit pair formula and the two signed tests on the given tori. -/
structure RootTests (gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))) where
  dual : E.datum.Y →+ Additive ℂˣ
  pairs : (V.initialLattice E).FirstPairs (Barred.evaluation Q) dual
  signed : E.Signed (N₀) ((C₀).fixed Q) Q.coordinate.ν gamma

variable {V E} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

theorem RootTests.exists_subsystem (h : V.RootTests E gamma) (hf : DiagramPinnedFormStatement) :
    ∃ (t : V.secondPin.rootDatum.Base) (R : V.Barred t),
      V.IsAmbientChamber (C₀) t ∧ Nonempty (R.Subsystem E) ∧
      E.Signed R.group.datum (R.inclusion (s₀) (C₀)) Q.coordinate.ν gamma := by
  obtain ⟨t, ch, ⟨R⟩⟩ := V.exists_ambient_chamber (C₀) E.based
  have hs : E.Signed R.group.datum (R.inclusion (s₀) (C₀)) Q.coordinate.ν gamma :=
    E.signed_reindex (N := (N₀)) (N' := R.group.datum) R.comparison.e h.signed
  have hp : (R.fixedLattice E (s₀)).FirstPairs (Barred.evaluation Q) h.dual :=
    ((V.initialLattice E).firstPairs_reindex (H := R.group.datum) R.comparison.e).mpr h.pairs
  obtain ⟨N, _⟩ := Barred.exists_neutral (R := R) (E := E) hf hp hs
  exact ⟨t, R, ch, ⟨N.subsystem hs⟩, hs⟩

end DiagramOriginalDirection

open DiagramOriginalDirection
universe a b d e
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

/-- Construct the root comparison, choosing both chambers and the neutral form. -/
theorem comparison_of_tests (hf : DiagramPinnedFormStatement) (p : DiagramOriginalPinning T)
    (h : z.direction.RootTests p (W.point (P.L.q j.val))) : Nonempty (W.RootComparison j z) := by
  obtain ⟨t, R, ch, ⟨S⟩, hs⟩ := h.exists_subsystem hf
  exact ⟨W.comparisonOfSubsystem j z p S ch hs⟩

variable (hp : D.HasPinning) (row : W.Row j)
  (classes : DiagramMatchingClassesStatement.{a,b,d,e,0,0}) (hn : D.HasRootNorms)

include row classes hn in
/-- Compact matching with the root tests on one unramified position.
The chambers, the neutral form and the covers are constructed afterwards. -/
theorem compact_of_tests (hf : DiagramPinnedFormStatement) (ht : TorsionCoordinatesStatement)
    (hc : IsCompactElement (W.point (P.L.q j.val)))
    (tests : ∀ (f : RegularDiagramFibre C.O γ₀) (I : DiagramJordan D γ₀),
      (C.O.diagramLocus γ₀).Nonempty → (C.O.diagramLocus I.ε).Nonempty →
      ¬ I.RamifiedClass f (W.rational _) → Nonempty (W.PositionedDiagram j I) →
      ∃ (Z : W.PositionedDiagram j I) (p : DiagramOriginalPinning T),
        Nonempty (Z.base.direction.RootTests p γ₀)) :
    (C.O.diagramLocus γ₀ = ∅ ∧ W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧
      IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0) ∨
    ∃ (f : RegularDiagramFibre C.O γ₀) (I : DiagramJordan D γ₀),
      (C.O.diagramLocus γ₀).Nonempty ∧ (C.O.diagramLocus I.ε).Nonempty ∧
      (I.RamifiedClass f (W.rational _) ∨
        ∃ (Z : W.PositionedDiagram j I) (R : W.RootComparison j Z.base)
          (S : Z.Matching hp), S.charts = R.covered.roots.charts) := by
  apply W.compact_of_comparison j hp row classes hn ht hc
  intro f I he hi hr pos
  obtain ⟨Z, p, ⟨h⟩⟩ := tests f I he hi hr pos
  exact ⟨Z, W.comparison_of_tests j hf p h⟩

end Unramified.PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted
