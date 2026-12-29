import Langlands.Endoscopy.Weighted.PinnedFullBranches
import Langlands.Endoscopy.Weighted.PinnedTorsionCoordinates

/-! # Inertia at torsion centralizers without integral positions -/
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
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- Realize the first pinned vertex of a Lie diagram as the connected
centralizer of the torsion part at a rational representative. -/
structure JordanPinning (Q : DiagramJordan D γ₀) (m₁ : DiagramPinned F (SeparableClosure F)) where
  y : D.H.affinePoints 𝔸
  rational : C.Z.RationalH (MulAut.conj y γ₀)
  α : Aut D.H
  action : D.H.affinePointsTarget α.asIso.hom 𝔸 = (MulAut.conj (MulAut.conj y Q.ε)).toMonoidHom
  incl : m₁.group ⟶ D.H
  fixed : IsConnectedFixed α incl
  chamber : m₁.RationalChamber

variable (ht : PinnedTorsionCoordinatesStatement)
  (f : RegularDiagramFibre C.O (W.point (P.L.q j.val)))
  {Q : DiagramJordan D (W.point (P.L.q j.val))} {m₁ : DiagramPinned F (SeparableClosure F)}
  (B : W.JordanPinning j Q m₁)

include ht f B hp hn in
/-- Split the pinned torus over the inertia fixed field, lift the
unipotent part, then correct the representative and obtain a position. -/
theorem position_of_split (hs : m₁.UnramifiedTorus) : Nonempty (W.PositionedDiagram j Q) := by
  let Q' := Q.conjugate f (W.rational _) B.y B.rational
  let K : Q'.Centralizer := ⟨B.α, B.action, m₁.group, B.incl, B.fixed⟩
  obtain ⟨hG, hH⟩ := D.bounds_of_norms T hn
  obtain ⟨t, ⟨a⟩⟩ := ht (D := D) Q'.ε B.α m₁ B.incl Q'.torsion B.action B.fixed B.chamber hs
  obtain ⟨V'⟩ := Q'.representative (f.conjugate B.y) B.rational t a (K.neutral hH)
    diagramWeylLang diagramRemoval diagramExistence diagramGeometricClass hp hp.fixedRegularDirection
  obtain ⟨I⟩ := Q.combine f (W.rational _) B.y B.rational V' diagramRemoval diagramExistence
    diagramGeometricClass hp hp.fixedRegularDirection
  obtain ⟨U'⟩ := diagramUnramifiedStatement (D := D) hG hp.fixedRegularDirection C.O I.J.ε
    I.unit I.J.torsion (I.J.rational_part I.rational)
  obtain ⟨z⟩ := (W.frames hp).exists_base U' diagramLeviRealization hG
  exact ⟨I, U', z⟩

include ht f B hp hn in
theorem ramified_of_no_position (hz : IsEmpty (W.PositionedDiagram j Q)) :
    ¬ m₁.UnramifiedTorus :=
  fun hs => not_nonempty_iff.mpr hz (W.position_of_split j hp hn ht f B hs)

variable {n : ℕ} {X : Type u} [Fintype X] {S : SurvivingClasses P j (fun _ : Fin n => X)}
  (A₁ : ∀ y, ExponentialPosition J L S y) (R₁ : ∀ y, (A₁ y).FullTransfer)
  (V₁ : AmbientIntegrals T E) (hV : P.L.NeutralConjugacy)

include ht f hp hn V₁ hV in
/-- Absence of an integral position forces the nontrivial inertia
character of every shifted diagram in the family. -/
theorem zero_of_no_position (hz : IsEmpty (W.PositionedDiagram j Q))
    (B₁ : ∀ y, W.JordanPinning j Q (A₁ y).shift.m)
    (hs : ∀ y, (A₁ y).shift.n.UnramifiedTorus)
    (hm : ∀ y, (R₁ y).chart.target.NeutralRoots) :
    (∀ y, (R₁ y).chart.multiplier (A₁ y).V₁ (R₁ y).integral ≠ 1) ∧
      (P.sums j).transferred = 0 := by
  have hr := fun y => W.ramified_of_no_position j hp hn ht f (B₁ y) hz
  exact ⟨fun y => (R₁ y).nontrivial (B₁ y).chamber (hs y) (hr y) (hm y),
    ExponentialPosition.FullTransfer.transferred_zero A₁ R₁ (fun y => (B₁ y).chamber)
      hs hr hm V₁ hV⟩

end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
