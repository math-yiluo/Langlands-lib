import Langlands.Endoscopy.Weighted.PinnedNormalizedFactor
import Langlands.Endoscopy.Weighted.CommonAdjointEvaluation
import Langlands.Endoscopy.Weighted.CommonCoverExponential
import Langlands.Endoscopy.Weighted.CommonLeviPlacement
import Langlands.Endoscopy.Weighted.CommonTorusPlacement
import Langlands.Endoscopy.Weighted.PinnedRegular

/-! # Comparison data on the covers of a positioned diagram -/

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
local notation "B₀" => S.descent.covered.matching.matching
open CommonTwists GeometricIntegralForms LatticeExponential

/-- Use the original face and the integral alignment of this very matching. -/
def placed : (W.frames hp).Positioned (j := j) Z.representative Z.diagram
    S.charts.reference S.charts.parabolic where
  toCovered := S.descent.covered
  base := S.descent.base
  centralizer := S.descent.roots
  face := S.descent.face
  integral := S.descent.integral

/-- The initial splitting for any refinement of the same twists. -/
def initialSplit (R₁ : (D₀).Refined) (i : (D₀).Twists) : R₁.InitialSplit i :=
  alignedSplit (B₁).matching ((B₁).covers.attached i) (S.placed.aligned S.charts.borel i)
    R₁ ((B₁).covers.cover i)

/-- Restriction on the abstract Levi implies restriction in scheme coordinates. -/
theorem levi_character (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω) :
    P.L.ω.comp (B₀).levi.equiv.toMonoidHom =
      (ω.comp E.ambient.toMonoidHom).comp (rationalPoints.map m) := by
  have he := ((W.frames hp).ambient (B₀).realization).group
  apply MonoidHom.ext
  intro x
  exact (DFunLike.congr_fun hω ((B₀).levi.equiv x)).symm.trans
    (congrArg ω (((B₀).levi.equiv_val x).trans (DFunLike.congr_fun he x).symm))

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

/-- Construction at one twist from the identification of the ambient weight,
the source parameter, the group presentation and the pinned base actions. -/
def leviData (N : W.HyperspecialLifts hp) (ω : P.R.G →* ℂˣ)
    (hω : ω.comp P.M.subtype = P.L.ω)
    (hparam : ω.comp E.ambient.toMonoidHom = b₁.e.omega b₁.c b₁.phase)
    (source : R₁.SourceParameter i P₀)
    (ha : (V₁).Compatible) (hf : (V₁).GroupFormula r₀) : R₁.LeviData C₁ r₀ i :=
  ⟨V₁, (S.levi_character ω hω).trans
    (congrArg (fun χ => MonoidHom.comp χ (rationalPoints.map m)) hparam),
    P₀, source, (V₁).project ha, S.initialSplit R₁ i, J.base, N.chart.origin.val,
    N.source, N.target, (V₁).reads r₀ hf ((V₁).project ha)⟩

/-- The relative constant of the matching on the full cover is precisely
the residual multiplier at the actual product. -/
theorem relative_phi (N : W.HyperspecialLifts hp) (hn : D.HasRootNorms)
    (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω)
    (hparam : ω.comp E.ambient.toMonoidHom = b₁.e.omega b₁.c b₁.phase)
    (source : R₁.SourceParameter i P₀) (ha : (V₁).Compatible) (hf : (V₁).GroupFormula r₀)
    (x : (D₀).Classes) (a : (R₁.refinement i).orbit x) :
    W.absoluteFactor j hp (S.phi ((B₁).refined.pairEquiv ⟨i,x⟩)) *
      (ω ((R₁.refinement i).transporter x a) : ℂ) =
    ((V₁).pinning r₀).relative * R₁.lieFactor C₁ ⟨x,a⟩ := by
  let D₁ := S.leviData r₀ P₀ h₀ b₁ N ω hω hparam source ha hf
  exact (S.compare_phi D₁ ω hω x a).trans
    (congrArg (fun c : ℂ => c * R₁.lieFactor C₁ ⟨x,a⟩) (S.scalar_relative N hn D₁))

end PositionedDiagram.Matching
end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
