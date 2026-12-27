import Langlands.Endoscopy.Weighted.PinnedOriginalIntegral
import Langlands.Endoscopy.Weighted.TwistAmbientMetric

/-! # Descent of a single ambient group formula -/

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

open CommonTwists
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000

/-- A fixed metric and a fixed ambient character for the regular group
formula at all labels of the initial group datum. No chart at a
semisimple part, transfer factor comparison or descent data occur here. -/
structure AmbientIntegrals (T : TwistedLeviModel A U m) (E : TwistChart U V) where
  metric : T.AmbientMetric.{0,w,e}
  ω : P.R.G →* ℂˣ
  character : AmbientWeight E ω
  original : ∀ j (r : P.Rep j), OriginalIntegral T E ω
    (metric.levi.toLeviTorus metric.realization) r

namespace AmbientIntegrals
variable (W : AmbientIntegrals T E)
  {H : Type*} [Group H] [TopologicalSpace H] {i : rationalPoints G →* H} {f : Y → H}
  {p₀ : CentralizerPoint T i f} {C₀ : CentralizerModel p₀} (L₀ : CentralizerLevi C₀)

/-- Choose the simultaneous arrangement with the prescribed weight. -/
def arrangement : CentralizerArrangement.{0,w,_,e} L₀ :=
  (W.metric.exists_arrangement p₀ C₀ L₀).choose

theorem weight : T.originalWeight (W.arrangement L₀).V' = W.metric.weight :=
  (W.metric.exists_arrangement p₀ C₀ L₀).choose_spec

/-- The original distribution is unchanged in the simultaneous arrangement.
The same normalized stabilizer and quotient measures are retained. -/
def atLevi {j : P.L.rows.regular} (r : P.Rep j) :
    OriginalIntegral T E W.ω (W.arrangement L₀).V' r where
  orbit := (W.original j r).orbit
  unit := (W.original j r).unit
  formula := by
    rw [W.weight L₀]
    exact (W.original j r).formula

end AmbientIntegrals

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

namespace Target
variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {R : Target J C} {j : P.L.rows.regular}
  {s c h b₀ g v₀ : DiagramPinned F (SeparableClosure F)}
  {L₁ : DiagramLieData s c h b₀ g} {U₁ : DiagramReferenceCoordinates D L₁.D s.datum}

namespace Positioned
variable {J₀ : DiagramJordan D (R.point (P.L.q j.val))} {I : IntegralRepresentative C.O J₀}
  {Q : DiagramUnramified C.O I.J.ε} {q : DiagramParabolicLift L₁ v₀}
  (B₁ : R.Positioned (j := j) I Q U₁ q) (W : AmbientIntegrals T E)

/-- The family of arrangements is chosen using the one ambient metric. -/
def arrangements : B₁.Arrangements := fun i =>
  W.arrangement ((B₁.covers.cover i).face.toLevi (B₁.covers.cover i).fits)

theorem weights (i : B₁.matching.twists.Twists) :
    T.originalWeight (B₁.arrangements W i).V' = W.metric.weight := W.weight _

/-- The same group formula gives all of the original integrals on the
surviving labels, independently of the position of the semisimple part. -/
def originals : B₁.OriginalIntegrals (B₁.arrangements W) W.ω :=
  fun i x => W.atLevi _ (B₁.matching.twists.family.classes.label ⟨i,x⟩)

/-- Simultaneous measured descent data from the fixed ambient formula
and the pinned factors, for the unramified alignment. -/
def measured (H₁ : DiagramOriginalBorel T U₁) (hn : GeometricNeutral R.model)
    (B₂ : B₁.covers.PinnedFamily) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    (C₁ : B₁.refined.toShift.shifted.PinnedChart T₀) (R₁ : B₁.refined.Factors C₁) :
    B₁.covers.Integrals B₁.refined B₂ C₁ R₁ :=
  B₁.integrals H₁ (B₁.arrangements W) W.ω B₂ C₁ R₁ W.character hn (B₁.originals W)

end Positioned
end Target
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
