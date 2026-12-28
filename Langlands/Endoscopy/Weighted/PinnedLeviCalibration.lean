import Langlands.Endoscopy.Weighted.PinnedLeviComparison
import Langlands.Endoscopy.Weighted.CommonLeviReduction

/-! # Reference calibration on the smaller simply connected Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts
open scoped GeometricLie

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

local notation "γ₀" => W.point (P.L.q j.val)
variable (hp : D.HasPinning) (row : W.Row j)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

local notation "Δ₀" => C.O.diagramLocus (W.point (P.L.q j.val))

open Principal TorusAbelianization LocalDuality

variable {W j hp}
variable {Q : DiagramJordan D (W.point (P.L.q j.val))} {Z : W.PositionedDiagram j Q}

namespace PositionedDiagram.Matching
variable (S : Z.Matching hp)
local notation "D₀" => S.descent.covered.matching.twists
local notation "B₁" => S.descent.covered
open CommonTwists GeometricIntegralForms LatticeExponential

variable {R₁ : S.descent.covered.matching.twists.Refined}
  {T₁ : CommGroupScheme (Spec (CommRingCat.of F))}
  {C₁ : R₁.toShift.shifted.PinnedChart T₁} (r₀ : C₁.RootConditions)
  {i : S.descent.covered.matching.twists.Twists}
  (P₀ : R₁.toShift.shifted.TorusPlacement (R₁.schemeInclusion i))
  {C₀ H₀ : GroupScheme (Spec (CommRingCat.of F))} {δ : H₀ ⟶ G} {π : C₀ ⟶ H₀}
  (h₀ : IsSimplyConnectedDerivedCover δ π)
variable (b₁ : C₁.LeviMatching ((S.descent.covered.covers.attached i).ambientPlacement P₀)
  h₀ (m := m) (t := P₀.t) rfl)
local notation "V₁" => Attached.CoverMap.fullTorus (P₀ := P₀)
  (U₁ := S.descent.covered.covers.cover i) h₀ b₁

/-- Keep both tori fixed throughout the family by correcting their embeddings. -/
abbrev placement (R₁ : (D₀).Refined) (i : (D₀).Twists) :=
  Refined.correctedPlacement R₁.originalPlacement i

/-- The reference comparison is made on the smaller simply connected Levi,
using the cover of the source parameter. -/
def ReducedCalibration (source : R₁.SourceParameter i P₀) : Prop :=
  ∃ (words : Attached.CoverMap.PinningWords (N := S.descent.covered.covers.attached i)
      (J := R₁) (C₁ := C₁) P₀ h₀ b₁ source.sc)
    (reference : CoveringLevi.MatchedPinning.Reference F)
    (realization : (words.reduced (S.descent.covered.covers.cover i) r₀).Realization),
    realization.model.bundle = reference.realization.model.bundle

variable {P₀ h₀ b₁ r₀} {source : R₁.SourceParameter i P₀}
  (K : S.ReducedCalibration r₀ P₀ h₀ b₁ source)

include K in
theorem ReducedCalibration.relative : ((V₁).pinning r₀).relative = 1 := by
  obtain ⟨w, ref, model, he⟩ := K
  exact w.normalized (S.descent.covered.covers.cover i) r₀ ref model he

theorem ReducedCalibration.scalar_one
    (K : S.ReducedCalibration r₀ P₀ h₀ b₁ source)
    (N : W.HyperspecialLifts hp) (hn : D.HasRootNorms)
    (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω)
    (hparam : ω.comp E.ambient.toMonoidHom = b₁.e.omega b₁.c b₁.phase)
    (ha : (V₁).Compatible) (hf : (V₁).GroupFormula r₀) :
    (S.leviData r₀ P₀ h₀ b₁ N ω hω hparam source ha hf).κ = 1 :=
  Units.ext ((S.scalar_relative N hn
    (S.leviData r₀ P₀ h₀ b₁ N ω hω hparam source ha hf)).trans
    (ReducedCalibration.relative S (R₁ := R₁) (C₁ := C₁) (r₀ := r₀) (i := i)
      (P₀ := P₀) (h₀ := h₀) (b₁ := b₁) (source := source) K))

/-- Use the same representative for the transporter and the Lie argument. -/
theorem ReducedCalibration.compare
    (K : S.ReducedCalibration r₀ P₀ h₀ b₁ source)
    (N : W.HyperspecialLifts hp) (hn : D.HasRootNorms)
    (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω)
    (hparam : ω.comp E.ambient.toMonoidHom = b₁.e.omega b₁.c b₁.phase)
    (ha : (V₁).Compatible) (hf : (V₁).GroupFormula r₀)
    (x : (D₀).Classes) (a : (R₁.refinement i).orbit x) :
    W.absoluteFactor j hp (S.phi ((B₁).refined.pairEquiv ⟨i,x⟩)) *
      (ω ((R₁.refinement i).transporter x a) : ℂ) = R₁.lieFactor C₁ ⟨x,a⟩ :=
  (S.relative_phi r₀ P₀ h₀ b₁ N hn ω hω hparam source ha hf x a).trans
    ((congrArg (fun c : ℂ => c * R₁.lieFactor C₁ ⟨x,a⟩)
      (ReducedCalibration.relative S (R₁ := R₁) (C₁ := C₁) (r₀ := r₀) (i := i)
        (P₀ := P₀) (h₀ := h₀) (b₁ := b₁) (source := source) K)).trans (one_mul _))

end PositionedDiagram.Matching
end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
