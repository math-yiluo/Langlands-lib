import Langlands.Endoscopy.Weighted.PinnedRegular
import Langlands.Endoscopy.Weighted.CommonMeasuredFamily
import Langlands.Endoscopy.Weighted.CommonGroupCharacter
import Langlands.Endoscopy.Weighted.TwistOriginalIntegral
import Langlands.Endoscopy.Weighted.DiagramGeometricExpProof
import Langlands.Endoscopy.Weighted.CentralizerArrangementProof

/-! # Original integral data for the pinned unramified family -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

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

namespace Target
variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (R : Target J C) {j : P.L.rows.regular}
  {s c h b₀ g v₀ : DiagramPinned F (SeparableClosure F)}
  {L₁ : DiagramLieData s c h b₀ g} {U₁ : DiagramReferenceCoordinates D L₁.D s.datum}

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000

namespace Positioned
variable {R} {J₀ : DiagramJordan D (R.point (P.L.q j.val))} {I : IntegralRepresentative C.O J₀}
  {Q : DiagramUnramified C.O I.J.ε} {q : DiagramParabolicLift L₁ v₀}
  (B₁ : R.Positioned (j := j) I Q U₁ q) (H₁ : DiagramOriginalBorel T U₁)

open CommonTwists

/-- Root arrangements for the different ambient centralizers of the
same matched row. The root spaces may vary with the twist. -/
abbrev Arrangements :=
  ∀ i, CentralizerArrangement.{0,w,0,e}
    ((B₁.covers.cover i).face.toLevi (B₁.covers.cover i).fits)

theorem exists_arrangements : Nonempty B₁.Arrangements :=
  ⟨fun _ => Classical.choice (centralizerArrangement T _ _ _)⟩

variable (A₁ : B₁.Arrangements) (ω : P.R.G →* ℂˣ)

/-- At each surviving label require only the defining group formula
with the ambient torus and metric of that twist's root arrangement. -/
abbrev OriginalIntegrals :=
  ∀ i x, OriginalIntegral T E ω (A₁ i).V'
    (B₁.matching.twists.family.classes.label ⟨i,x⟩)

variable (B₂ : B₁.covers.PinnedFamily) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : B₁.refined.toShift.shifted.PinnedChart T₀) (R₁ : B₁.refined.Factors C₁)

/-- Form the simultaneous descent data from a single group character,
the neutral subgroups of the matching datum, and the original integrals.
Root regularity, chart measures, level invariance, the exponential
decomposition and the comparison with all normalized pairs are derived. -/
def integrals (hw : AmbientWeight E ω) (hn : GeometricNeutral R.model)
    (original : B₁.OriginalIntegrals A₁ ω) :
    B₁.covers.Integrals B₁.refined B₂ C₁ R₁ where
  ω := ω
  restrict := hw.restrict
  neutral := hn.conjugacy
  exponential := diagramGeometricExp
  decomposition := (J.position L).2
  regular i := cover_regular B₁.matching (B₁.covers.attached i) (B₁.aligned H₁ i)
    B₁.refined (B₁.covers.cover i)
  chart := B₁.chart H₁ ω R₁.κ
  level i := hw.levelData (B₁.covers.cover i)
  arrangement := A₁
  cells i := Classical.choice ((A₁ i).exists_coverCells (B₂.torus i))
  evaluate i x O hu := TwistLevel.evaluation_of_original _ _ (original i x) O hu

end Positioned
end Target
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
