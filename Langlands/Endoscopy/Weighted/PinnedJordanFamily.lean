import Langlands.Endoscopy.Weighted.PinnedJordanChart
import Langlands.Endoscopy.Weighted.PinnedShiftInertia

/-! # Integral positions and scalar comparison from the Jordan charts -/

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

/-- The charts for the surviving classes of a torsion diagram, with
compatible embeddings in the centralizer at each twist. -/
structure JordanFamily (s : (p.original J.action).datum.Y →+ Additive ℂˣ)
    (Q : DiagramJordan D γ₀) where
  n : ℕ
  X : Type u
  [finite : Fintype X]
  S : SurvivingClasses P j (fun _ : Fin n => X)
  A₁ : ∀ y, ExponentialPosition J L S y
  R₁ : ∀ y, (A₁ y).FullTransfer
  chart : ∀ y, W.JordanChart j p s Q (R₁ y)

variable (ht : PinnedTorsionCoordinatesStatement) (V₁ : AmbientIntegrals T E)
  (hV : P.L.NeutralConjugacy) {s : (p.original J.action).datum.Y →+ Additive ℂˣ}
  (he : (p.original J.action).ReferenceEndoscopy s)

namespace JordanFamily
variable {W j p} {Q : DiagramJordan D (W.point (P.L.q j.val))} (I : W.JordanFamily j p s Q)

include hp hn ht V₁ hV he in
/-- In the absence of an integral position each twist admits a nontrivial
integral character. The associated permutations kill the transferred sum. -/
theorem cancellation (f : RegularDiagramFibre C.O γ₀) (hz : IsEmpty (W.PositionedDiagram j Q)) :
    (∀ y, (I.R₁ y).chart.multiplier (I.A₁ y).V₁ (I.R₁ y).integral ≠ 1) ∧
      (P.sums j).transferred = 0 := by
  let := I.finite
  have hr := fun y => W.ramified_of_no_position j hp hn ht f (I.chart y).pin hz
  have hrts := fun y => (I.chart y).neutral he
  exact ⟨fun y => (I.R₁ y).detects (I.chart y).pin.chamber (hr y) (hrts y),
    ExponentialPosition.FullTransfer.zero_of_inertia I.A₁ I.R₁ (fun y => (I.chart y).pin.chamber)
      hr hrts V₁ hV⟩

end JordanFamily

variable (ram : ∀ Q : DiagramJordan D (W.point (P.L.q j.val)), (C.O.diagramLocus Q.ε).Nonempty →
    IsEmpty (W.PositionedDiagram j Q) → Nonempty (W.JordanFamily.{a,b,d,e,w,u} j p s Q))
  (hf : DiagramPinnedFormStatement) (hs : DiagramTwistedSupportStatement)
  (hr : (p.original J.action).AmbientRegular (W.point (P.L.q j.val)))

include row hp hn ht V₁ hV he ram hf hs hr in
/-- For a nonzero row every Jordan decomposition admits an integral
position, and descent is possible at every such position. -/
theorem jordan_matching (h : (P.sums j).transferred ≠ 0) :
    Nonempty (DiagramJordan D γ₀) ∧ ∀ Q : DiagramJordan D γ₀,
      Nonempty (W.MatchingDescent j hp p Q) ∧
      ∀ Z : W.PositionedDiagram j Q, ∃ R : W.MatchingDescent j hp p Q, R.position = Z := by
  have hc : IsCompactElement γ₀ := by
    by_contra hc
    exact h (W.noncompact_diagram j hp row hc).2.2
  have hl : (P.locus j).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun h₀ => ?_
    exact h (GeometricLevi.zero_of_empty j h₀).2.2
  obtain ⟨f⟩ := W.regular_of_match j row hl
  refine ⟨(diagramJordan C.Z _ (W.rational _) hc f.endoscopic).1, fun Q => ?_⟩
  have at_pos := fun Z : W.PositionedDiagram j Q =>
    W.descent_at_position j hp row hn p hf hs he hr Z f
  refine ⟨?_, at_pos⟩
  by_cases hp₀ : Nonempty (W.PositionedDiagram j Q)
  · obtain ⟨Z⟩ := hp₀
    obtain ⟨R, _⟩ := at_pos Z
    exact ⟨R⟩
  have hε : (C.O.diagramLocus Q.ε).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun h₀ => ?_
    exact h (W.no_torsion_diagram j hp row Q h₀).2.2.2.2.2
  have hem := not_nonempty_iff.mp hp₀
  obtain ⟨I⟩ := ram Q hε hem
  exact (h (I.cancellation hp hn ht V₁ hV he f hem).2).elim

variable (N : W.HyperspecialLifts hp) {n : ℕ} {X : Type u} [Fintype X]
  {S : SurvivingClasses P j (fun _ : Fin n => X)} {y : Fin n}
  {A₁ : ExponentialPosition J L S y} (R₁ : A₁.FullTransfer)

include row hp hn ht V₁ hV he ram hf hs hr N in
/-- Normalize a chosen twist using the common pinning and read exactly
the embedded argument in the Lie integral and in its transfer factor. -/
theorem jordan_normalized (h : (P.sums j).transferred ≠ 0)
    (cal : ∀ (Q : DiagramJordan D γ₀) (_ : W.MatchingDescent j hp p Q),
      ∃ (B₁ : R₁.read.data.Reduction) (U₁ : (R₁.reduced B₁).Realization)
        (ref : CoveringLevi.MatchedPinning.Reference F),
        U₁.model.bundle = ref.realization.model.bundle) :
    R₁.multiplier = 1 ∧ ∀ (x : X) (c : A₁.shifted.R.orbit x),
      (R₁.presentation V₁ hV).X₀.point ⟨x,c⟩ = A₁.action.embed (A₁.shifted.point ⟨x,c⟩) ∧
      ((V₁.ω (S.g ⟨y,x⟩) : ℂ) * (P.sums j).factor (S.label ⟨y,x⟩)) *
        (V₁.ω (A₁.shifted.R.transporter x c) : ℂ) = R₁.factor ⟨x,c⟩ := by
  obtain ⟨⟨Q⟩, hm⟩ := W.jordan_matching j hp row hn p ht V₁ hV he ram hf hs hr h
  obtain ⟨R⟩ := (hm Q).1
  obtain ⟨B₁, U₁, ref, eq⟩ := cal Q R
  let H := R.hyperspecialRow hn N
  let M := R₁.calibration H B₁ U₁ ref eq
  exact ⟨R₁.multiplier_one H M, fun x c => ⟨(R₁.same_point V₁ hV ⟨x,c⟩).1,
    R₁.hyperspecial H V₁ hV M x c⟩⟩

end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
