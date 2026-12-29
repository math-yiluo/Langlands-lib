import Langlands.Endoscopy.Weighted.PinnedFullRamification

/-! # Matching and normalization for a nonzero transferred row -/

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

/-- Geometric data used on a torsion diagram without integral positions.
This family need only be supplied on that branch. -/
structure InertiaFamily (Q : DiagramJordan D γ₀) where
  n : ℕ
  X : Type u
  [finite : Fintype X]
  S : SurvivingClasses P j (fun _ : Fin n => X)
  A₁ : ∀ y, ExponentialPosition J L S y
  R₁ : ∀ y, (A₁ y).FullTransfer
  pin : ∀ y, W.JordanPinning j Q (A₁ y).shift.m
  split : ∀ y, (A₁ y).shift.n.UnramifiedTorus
  roots : ∀ y, (R₁ y).chart.target.NeutralRoots

variable (ht : PinnedTorsionCoordinatesStatement) (V₁ : AmbientIntegrals T E)
  (hV : P.L.NeutralConjugacy)
  (ram : ∀ Q : DiagramJordan D (W.point (P.L.q j.val)), (C.O.diagramLocus Q.ε).Nonempty →
    IsEmpty (W.PositionedDiagram j Q) → Nonempty (W.InertiaFamily.{a,b,d,e,w,u} j Q))

include row hp hn ht V₁ hV ram in
/-- Nonvanishing forces a position for every Jordan decomposition, even
when the choices of surviving classes depend on the decomposition. -/
theorem positioned_of_nonzero (h : (P.sums j).transferred ≠ 0) :
    Nonempty (RegularDiagramFibre C.O γ₀) ∧ Nonempty (DiagramJordan D γ₀) ∧
      ∀ Q : DiagramJordan D γ₀, Nonempty (W.PositionedDiagram j Q) := by
  have hc : IsCompactElement γ₀ := by
    by_contra hc
    exact h (W.noncompact_diagram j hp row hc).2.2
  have hl : (P.locus j).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun h₀ => ?_
    exact h (GeometricLevi.zero_of_empty j h₀).2.2
  obtain ⟨f⟩ := W.regular_of_match j row hl
  refine ⟨⟨f⟩, (diagramJordan C.Z _ (W.rational _) hc f.endoscopic).1, ?_⟩
  intro Q
  have hε : (C.O.diagramLocus Q.ε).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun h₀ => ?_
    exact h (W.no_torsion_diagram j hp row Q h₀).2.2.2.2.2
  by_contra hz
  have hem := not_nonempty_iff.mp hz
  obtain ⟨I⟩ := ram Q hε hem
  let := I.finite
  exact h (W.zero_of_no_position j hp hn ht f I.A₁ I.R₁ V₁ hV hem I.pin I.split I.roots).2

variable (hf : DiagramPinnedFormStatement) (hs : DiagramTwistedSupportStatement)
  {s : (p.original J.action).datum.Y →+ Additive ℂˣ}
  (he : (p.original J.action).ReferenceEndoscopy s)
  (hr : (p.original J.action).AmbientRegular (W.point (P.L.q j.val)))

include row hp hn ht V₁ hV ram hf hs he hr in
theorem matching_of_nonzero (h : (P.sums j).transferred ≠ 0) :
    Nonempty (DiagramJordan D γ₀) ∧ ∀ Q : DiagramJordan D γ₀,
      Nonempty (W.MatchingDescent j hp p Q) ∧
      ∀ Z : W.PositionedDiagram j Q, ∃ R : W.MatchingDescent j hp p Q, R.position = Z := by
  obtain ⟨⟨f⟩, hQ, hpos⟩ := W.positioned_of_nonzero j hp row hn ht V₁ hV ram h
  refine ⟨hQ, fun Q => ?_⟩
  have at_pos := fun Z : W.PositionedDiagram j Q =>
    W.descent_at_position j hp row hn p hf hs he hr Z f
  obtain ⟨Z⟩ := hpos Q
  obtain ⟨R, _⟩ := at_pos Z
  exact ⟨⟨R⟩, at_pos⟩

open RootCharacter
variable (N : W.HyperspecialLifts hp) {n : ℕ} {X : Type u} [Fintype X]
  {S : SurvivingClasses P j (fun _ : Fin n => X)} {y : Fin n}
  {A₁ : ExponentialPosition J L S y} (R₁ : A₁.FullTransfer)

include row hp hn ht V₁ hV ram hf hs he hr N in
/-- For any chosen twist on a nonzero row, the original summand, the
absolute product and its corrected expression give the same Lie factor.
The presentation uses the image of that very Lie argument. -/
theorem normalized_of_nonzero (h : (P.sums j).transferred ≠ 0)
    (cal : ∀ (Q : DiagramJordan D γ₀) (_ : W.MatchingDescent j hp p Q),
      ∃ (B₁ : R₁.read.data.Reduction) (U₁ : (R₁.reduced B₁).Realization)
        (ref : CoveringLevi.MatchedPinning.Reference F),
        U₁.model.bundle = ref.realization.model.bundle) :
    R₁.multiplier = 1 ∧ ∀ (x : X) (c : A₁.shifted.R.orbit x),
      (R₁.presentation V₁ hV).X₀.point ⟨x,c⟩ = A₁.action.embed (A₁.shifted.point ⟨x,c⟩) ∧
      ((V₁.ω (S.g ⟨y,x⟩) : ℂ) * (P.sums j).factor (S.label ⟨y,x⟩)) *
        (V₁.ω (A₁.shifted.R.transporter x c) : ℂ) = R₁.factor ⟨x,c⟩ ∧
      (R₁.read.product x : ℂ) * (V₁.ω (A₁.shifted.R.transporter x c) : ℂ) =
        R₁.factor ⟨x,c⟩ ∧
      ((R₁.read.correctedProduct x : ℂ) *
        typeThreeCorrection (R₁.chart.matchedRoots R₁.roots).q.factor) *
        (V₁.ω (A₁.shifted.R.transporter x c) : ℂ) = R₁.factor ⟨x,c⟩ := by
  obtain ⟨⟨Q⟩, hm⟩ := W.matching_of_nonzero j hp row hn p ht V₁ hV ram hf hs he hr h
  obtain ⟨R⟩ := (hm Q).1
  obtain ⟨B₁, U₁, ref, eq⟩ := cal Q R
  let H := R.hyperspecialRow hn N
  let M := R₁.calibration H B₁ U₁ ref eq
  exact ⟨R₁.multiplier_one H M, fun x c => ⟨(R₁.same_point V₁ hV ⟨x,c⟩).1,
    R₁.hyperspecial H V₁ hV M x c, R₁.mw H V₁ hV M x c, R₁.corrected H V₁ hV M x c⟩⟩

end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
