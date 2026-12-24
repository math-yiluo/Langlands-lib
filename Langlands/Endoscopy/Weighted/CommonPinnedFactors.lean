import Langlands.Endoscopy.Weighted.CommonPinnedAction
import Langlands.Endoscopy.Weighted.LeviSourceFactor
import Langlands.Endoscopy.Weighted.LeviNormalizedIntegral

/-! # Absolute comparison on the common refined classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

namespace Refined

variable {D₀} (J : D₀.Refined) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : J.toShift.shifted.PinnedChart T₀)

open CoveringLevi SimultaneousTransfer
set_option maxRecDepth 4096

/-- Match the separate twisted expansions to one Lie target. The transporter
    compatibility is on Lie space, before taking rational orbits. -/
structure Factors where
  matched : ∀ i, CoveringLevi.MatchedExpansion D₀.family.classes i (J.refinement i) (J.levi i)
  transport : ∀ i, LieOrbitFactor.Transport (matched i).E.orbit C₁.target.orbit
  character : ∀ i, C₁.target.CharacterTransport (matched i).E (transport i)
  compatible : ∀ i v, (GeometricLie.extend (SeparableClosure F) D₀.upper.group v).val =
    (transport i).point ((matched i).f v)

namespace Factors
variable {J C₁} (R₁ : J.Factors C₁)

/-- The scalar is computed at the base of the twist. -/
def κ (i : D₀.Twists) : ℂˣ := (R₁.matched i).scalar C₁.target

theorem source (i : D₀.Twists) (x : D₀.Classes) (a : (J.refinement i).orbit x) :
    D₀.family.classes.sourceFactor ⟨i,x⟩ *
      (P.L.ω (CoveringLevi.MatchedExpansion.leviTransporter (P := P) (J := fun _ : D₀.Twists => D₀.Classes)
        (y := i) (A := J.refinement i) (h := J.levi i) x a) : ℂ) =
    (R₁.κ i : ℂ) * J.lieFactor C₁ ⟨x,a⟩ := by
  exact (R₁.matched i).compare_source (R₁.transport i) (R₁.character i) x a
    (J.point ⟨x,a⟩) (R₁.compatible i (J.point ⟨x,a⟩))

/-- The weighted coefficient uses the original group representative and
    the same transporter whose inverse acts on the Lie point. -/
theorem compare (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω)
    (hn : P.L.NeutralConjugacy) (i : D₀.Twists) (x : D₀.Classes) (a : (J.refinement i).orbit x) :
    ((ω (D₀.family.classes.g ⟨i,x⟩) : ℂ) * (P.sums j).factor (D₀.family.classes.label ⟨i,x⟩)) *
      (ω ((J.refinement i).transporter x a) : ℂ) =
    (R₁.κ i : ℂ) * J.lieFactor C₁ ⟨x,a⟩ := by
  let W₀ : Empty → LieDescentRow.{0,0,0,0,0,0} F := Empty.elim
  let V : ClassDescent D₀.family.classes W₀ :=
    { ω := ω, A := J.refinement, levi := J.levi, κ := R₁.κ
      classes := fun _ t => t.elim
      embed := fun _ t => t.elim
      points := fun _ t => t.elim }
  have hm := D₀.family.classes.moved_sourceFactor V hω hn ⟨i,x⟩
  have ht := DFunLike.congr_fun hω (CoveringLevi.MatchedExpansion.leviTransporter (P := P) (J := fun _ : D₀.Twists => D₀.Classes)
        (y := i) (A := J.refinement i) (h := J.levi i) x a)
  exact (congrArg₂ (· * ·) hm (congrArg Units.val ht)).trans (R₁.source i x a)

/-- Unramified comparison data for one twist, independent of its classes. -/
structure AbsoluteData (i : D₀.Twists) where
  roots : C₁.target.CommonMatch (R₁.matched i).R
  generators : LieSplitting.CommonGenerators (R₁.matched i).E.p C₁.target.Z.splitting (R₁.transport i)
  reference : CoveringLevi.MatchedPinning.Reference F
  realization : (R₁.matched i).E.Realization
  common : realization.model.bundle = reference.realization.model.bundle

def EqualLifts (i : D₀.Twists) : Prop :=
  P.L.U.target.lift (P.L.q j.val) =
    P.L.U.source.lift (P.L.P.left (R₁.matched i).e₀ (R₁.matched i).η₀)

theorem equalLifts_of_mem (i : D₀.Twists)
    (hδ : P.L.q j.val ∈ (P.L.U.target.extension (R₁.matched i).o').coset)
    (hγ : P.L.P.left (R₁.matched i).e₀ (R₁.matched i).η₀ ∈
      (P.L.U.source.extension (R₁.matched i).o).coset) : R₁.EqualLifts i := by
  unfold EqualLifts
  rw [P.L.U.target.lift_eq (R₁.matched i).ho', P.L.U.source.lift_eq (R₁.matched i).ho,
    ExtensionData.value_of_mem _ hδ, ExtensionData.value_of_mem _ hγ]

namespace AbsoluteData
variable {R₁} {i : D₀.Twists} (H₀ : R₁.AbsoluteData i)

include H₀ in
theorem scalar : R₁.κ i = (P.L.U.target.lift (P.L.q j.val))⁻¹ *
    P.L.U.source.lift (P.L.P.left (R₁.matched i).e₀ (R₁.matched i).η₀) := by
  rw [κ, CoveringLevi.MatchedExpansion.scalar, H₀.roots.base_eq (R₁.matched i).E (R₁.transport i)
    ((R₁.character i).pulls (R₁.matched i).characters.restriction) H₀.generators.change,
    mul_div_cancel_right, P.L.U.target.lift_eq (R₁.matched i).ho',
    P.L.U.source.lift_eq (R₁.matched i).ho]
  exact H₀.reference.multiplier H₀.realization H₀.common _ _ _ _
    (R₁.matched i).characters.restriction

include H₀ in
theorem one_iff : R₁.κ i = 1 ↔ R₁.EqualLifts i := by
  rw [H₀.scalar, inv_mul_eq_one]
  rfl

include H₀ in
theorem normalized (hl : R₁.EqualLifts i) (ω : P.R.G →* ℂˣ)
    (hω : ω.comp P.M.subtype = P.L.ω) (hn : P.L.NeutralConjugacy)
    (x : D₀.Classes) (a : (J.refinement i).orbit x) :
    ((ω (D₀.family.classes.g ⟨i,x⟩) : ℂ) * (P.sums j).factor (D₀.family.classes.label ⟨i,x⟩)) *
      (ω ((J.refinement i).transporter x a) : ℂ) = J.lieFactor C₁ ⟨x,a⟩ := by
  rw [R₁.compare ω hω hn i x a, H₀.one_iff.mpr hl, Units.val_one, one_mul]

end AbsoluteData
end Factors
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
