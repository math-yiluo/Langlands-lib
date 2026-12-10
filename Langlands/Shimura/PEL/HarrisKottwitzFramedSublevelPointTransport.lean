import Langlands.AbelianScheme.Tate.WeilPathBaseChange
import Langlands.Shimura.PEL.HarrisKottwitzFramedSublevelPointLift
import Langlands.Shimura.PEL.HarrisTaylorLiePointTransport

/-! # Path transport of framed Harris sublevel lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  {Ω Ω' : Type} [Field Ω] [Field Ω']
  (htor : TorsionFiniteEtaleStatement.{0})

variable {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
  (b : T ⟶ S)
  {s : Spec (.of Ω) ⟶ T} {t : Spec (.of Ω') ⟶ T}
  {hs : ∀ Y : Cover T, Finite (Fiber s Y)}
  {ht : ∀ Y : Cover T, Finite (Fiber t Y)}
  (hsb : ∀ Y : Cover S, Finite (Fiber (s ≫ b) Y))
  (htb : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y))
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (huT : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(T, ⊤)))
  [hμfinS : ∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [hμetS : ∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [hμfinT : ∀ k : Index (fun _ => True), IsFinite (mu T k.val).X.hom]
  [hμetT : ∀ k : Index (fun _ => True), Etale (mu T k.val).X.hom]
  (dualData : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality b X)

local notation "dataAt" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
local notation "levelSubgroup" U => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "geo" => rationalWeilGeometricTransport

local notation "FrameA" X:max z:max => Tate.WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability (X).hasDual (X).geometry (X).inversePoincare
  (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) z
local notation "rightA" X:max z:max => Tate.weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) z
local notation "monA" X:max z:max hz:max => Tate.weilAdelicFrameMonodromyAction preservation composition
  unitCoherence associativity comparison symmetry stability compatibility
  geo (X).hasDual (X).geometry (X).inversePoincare
  (X).evaluation (X).polarization h (X).actionObj.action A (D.harrisHodgePELForm C)
  z hz htor huS (hμfin := hμfinS) (hμet := hμetS)
local notation "commA" X:max z:max hz:max => Tate.weilAdelicFrameActionsComm preservation composition
  unitCoherence associativity comparison symmetry stability compatibility
  geo (X).hasDual (X).geometry (X).inversePoincare
  (X).evaluation (X).polarization h (X).actionObj.action A (D.harrisHodgePELForm C)
  z hz htor huS (hμfin := hμfinS) (hμet := hμetS)
local notation "lamBC" X:max W:max => canonicalDualValuedBaseChange b (X).actionObj.abelianScheme
  preservation composition unitCoherence associativity comparison symmetry stability
  universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation (W).hasDual
  (W).geometry (W).inversePoincare (W).evaluation (X).polarization
local notation "iBC" X:max => (rationalBaseChangeEnd b (X).actionObj.abelianScheme).comp
  (X).actionObj.action
local notation "rightb" X:max W:max z:max => Tate.weilAdelicFrameRightAction preservation
  composition unitCoherence associativity comparison symmetry stability (W).hasDual
  (W).geometry (W).inversePoincare (W).evaluation compatibility (lamBC X W) h (iBC X) A
  (D.harrisHodgePELForm C) z
local notation "frameBC" X:max W:max z:max => Tate.weilAdelicFrameBaseChange b (X).actionObj.abelianScheme
  preservation composition unitCoherence associativity comparison symmetry stability
  universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation (W).hasDual
  (W).geometry (W).inversePoincare (W).evaluation compatibility (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) z

local notation "moveRep" => HarrisTaylorLieWeilLevel.pointMapRepresentative D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor
local notation "liftData" => framedSublevelPointLift D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor b
local notation "transA" X:max => Tate.weilAdelicFrameTransport preservation composition
  unitCoherence associativity comparison symmetry stability compatibility geo
  (X).hasDual (X).geometry (X).inversePoincare (X).evaluation (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) htor huS
  (hμfin := hμfinS) (hμet := hμetS)
local notation "transb" X:max W:max => Tate.weilAdelicFrameTransport preservation composition
  unitCoherence associativity comparison symmetry stability compatibility geo
  (W).hasDual (W).geometry (W).inversePoincare (W).evaluation (lamBC X W) h
  (iBC X) A (D.harrisHodgePELForm C) htor huT (hμfin := hμfinT) (hμet := hμetT)

/-- Form a framed sublevel lift at the first point and transport its fine orbit to the
second point. -/
def transportedFramedSublevelPointLift {U V : HarrisLevel D}
    (p : fiberFunctor s hs ≅ fiberFunctor t ht) (x : dataAt (s ≫ b) hsb htor huS U) :
    letI := auxiliaryStarRing D C
    letI := rightA x.1 (s ≫ b)
    letI := monA x.1 (s ≫ b) hsb
    letI := commA x.1 (s ≫ b) hsb
    ∀ (eta : FrameA x.1 (s ≫ b)),
      (∀ σ : FundamentalGroup s hs,
        fundamentalGroupMap b s (s ≫ b) rfl hs hsb σ • RightOrbit.mk (levelSubgroup V) eta =
          RightOrbit.mk (levelSubgroup V) eta) → dataAt t ht htor huT V :=
  fun eta hfix => moveRep huT p V (liftData s hsb hs huS huT dualData x eta hfix)

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- Transporting a framed sublevel lift along a path equals lifting the coarse
representative and frame transported along the pushed path. -/
theorem framedSublevelPointLift_transport {U V : HarrisLevel D}
    (p : fiberFunctor s hs ≅ fiberFunctor t ht) (x : dataAt (s ≫ b) hsb htor huS U) :
    letI := auxiliaryStarRing D C
    letI := rightA x.1 (s ≫ b)
    letI := monA x.1 (s ≫ b) hsb
    letI := commA x.1 (s ≫ b) hsb
    letI := rightA x.1 (t ≫ b)
    letI := monA x.1 (t ≫ b) htb
    letI := commA x.1 (t ≫ b) htb
    ∀ (eta : FrameA x.1 (s ≫ b))
      (hfixS : ∀ σ : FundamentalGroup s hs,
        fundamentalGroupMap b s (s ≫ b) rfl hs hsb σ • RightOrbit.mk (levelSubgroup V) eta =
          RightOrbit.mk (levelSubgroup V) eta),
      let pb := pathPushforward b hsb htb p
      let eta' := (transA x.1) pb eta
      ∀ (hfixT : ∀ σ : FundamentalGroup t ht,
        fundamentalGroupMap b t (t ≫ b) rfl ht htb σ • RightOrbit.mk (levelSubgroup V) eta' =
          RightOrbit.mk (levelSubgroup V) eta'),
        transportedFramedSublevelPointLift D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor b hsb huS huT dualData p x eta hfixS =
          liftData t htb ht huS huT dualData (moveRep huS pb U x) eta' hfixT := by
  let := auxiliaryStarRing D C
  intro eta hfixS pb eta' hfixT
  let W := dualData x.1
  let := rightb x.1 W t
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  change RightOrbit.mk (levelSubgroup V) ((transb x.1 W) p ((frameBC x.1 W s).symm eta)) =
    RightOrbit.mk (levelSubgroup V) ((frameBC x.1 W t).symm eta')
  apply congrArg (RightOrbit.mk (levelSubgroup V))
  exact (Tate.weilAdelicFrameBaseChange_symm_transport b x.1.actionObj.abelianScheme
    preservation composition unitCoherence associativity comparison symmetry stability universality
    x.1.hasDual x.1.geometry x.1.inversePoincare x.1.evaluation W.hasDual W.geometry
    W.inversePoincare W.evaluation compatibility x.1.polarization h x.1.actionObj.action A
    (D.harrisHodgePELForm C) htor hsb htb huS huT p eta).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
