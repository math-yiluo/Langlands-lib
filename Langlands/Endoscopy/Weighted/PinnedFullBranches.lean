import Langlands.Endoscopy.Weighted.PinnedFullKostant
import Langlands.Endoscopy.Weighted.PinnedMatchingDescent

/-! # Full transfer for the branches of pinned matching descent -/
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

/-- Keep the original target and pinning when passing from the constructed
matching to the row used for absolute normalization. -/
def MatchingDescent.hyperspecialRow {W : GeometricTarget J C} {j : P.L.rows.regular}
    {hp : D.HasPinning} {p : DiagramOriginalPosition T}
    {I : DiagramJordan D (W.point (P.L.q j.val))}
    (R : W.MatchingDescent j hp p I) (hn : D.HasRootNorms) (N : W.HyperspecialLifts hp) :
    J.HyperspecialRow L j :=
  ⟨C, W, hp, hn, N, I, R.position, R.matching⟩

variable (hf : DiagramPinnedFormStatement) (hs : DiagramTwistedSupportStatement)
  {s : (p.original J.action).datum.Y →+ Additive ℂˣ}
  (he : (p.original J.action).ReferenceEndoscopy s)
  (hr : (p.original J.action).AmbientRegular (W.point (P.L.q j.val)))
  (N : W.HyperspecialLifts hp)

include row hn hf hs he hr N in
/-- Each integral position over a represented row admits a matching with
the original pinning. Both lifts are evaluated on the original row. -/
theorem lifts_at_position (r : P.Rep j) {I : DiagramJordan D γ₀}
    (Z : W.PositionedDiagram j I) :
    (∃ R : W.MatchingDescent j hp p I, R.position = Z) ∧
    P.L.U.target.lift (P.L.q j.val) = 1 ∧ P.L.U.source.lift J.base = 1 := by
  obtain ⟨_, _, d₀, hd, _⟩ := (P.diagrams j).2 r
  obtain ⟨f⟩ := W.regular (P.L.q j.val) ⟨d₀, _, hd⟩
  obtain ⟨R, h⟩ := W.descent_at_position j hp row hn p hf hs he hr Z f
  exact ⟨⟨R,h⟩, (R.hyperspecialRow hn N).target_one r, N.source⟩

variable {n : ℕ} {B : Type u} [Fintype B] {S : SurvivingClasses P j (fun _ : Fin n => B)}
  (A₁ : ∀ y, ExponentialPosition J L S y) (R₁ : ∀ y, (A₁ y).FullTransfer)
  (V₁ : AmbientIntegrals T E) (hV : P.L.NeutralConjugacy)

include row hn hf hs he hr N hV in
/-- Apply the compact and integral alternatives before requesting any
ramification or calibration data on the surviving classes. -/
theorem transfer_branches (ht : TorsionCoordinatesStatement)
    (ram : ∀ (f : RegularDiagramFibre C.O γ₀) (I : DiagramJordan D γ₀),
      I.RamifiedClass f (W.rational _) → IsEmpty (W.PositionedDiagram j I) →
      ∀ y, (A₁ y).shift.m.RationalChamber ∧ (A₁ y).shift.n.UnramifiedTorus ∧
        ¬ (A₁ y).shift.m.UnramifiedTorus ∧ (R₁ y).chart.target.NeutralRoots)
    (cal : ∀ (I : DiagramJordan D γ₀) (_ : W.MatchingDescent j hp p I),
      ∀ y, Nonempty (R₁ y).Normalization) :
    (P.sums j).transferred = 0 ∨
      (∃ I : DiagramJordan D γ₀, Nonempty (W.MatchingDescent j hp p I)) ∧
      ∀ y, (R₁ y).multiplier = 1 ∧ ∀ (x : B) (c : (A₁ y).shifted.R.orbit x),
        ((V₁.ω (S.g ⟨y,x⟩) : ℂ) * (P.sums j).factor (S.label ⟨y,x⟩)) *
          (V₁.ω ((A₁ y).shifted.R.transporter x c) : ℂ) = (R₁ y).factor ⟨x,c⟩ := by
  rcases W.matching_descent j hp row hn p hf hs he hr ht with h | h | ⟨_, f, I, _, _, h⟩
  · exact .inl h.2.2.2
  · exact .inl h.2.2.2.2.2
  rcases h with ⟨hi, hz⟩ | ⟨⟨R⟩⟩
  · have H := ram f I hi hz
    exact .inl (ExponentialPosition.FullTransfer.transferred_zero A₁ R₁
      (fun y => (H y).1) (fun y => (H y).2.1) (fun y => (H y).2.2.1)
      (fun y => (H y).2.2.2) V₁ hV)
  · refine .inr ⟨⟨I, ⟨R⟩⟩, ?_⟩
    intro y
    obtain ⟨M⟩ := cal I R y
    let H := R.hyperspecialRow hn N
    exact ⟨(R₁ y).multiplier_one H M, (R₁ y).hyperspecial H V₁ hV M⟩

end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
