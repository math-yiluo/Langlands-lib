import Langlands.Shimura.PEL.HarrisKottwitzFramedSublevelComposition
import Langlands.Shimura.PEL.HarrisKottwitzFramedSublevelPointLift

/-! # Composition of framed Harris sublevel lifts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option hygiene false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open HarrisPolarizedWeilLevel
open NumberField _root_.Algebra Langlands.AbelianScheme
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
  [IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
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
  {S T R : Scheme.{0}} (b : T ⟶ S) (c : R ⟶ T)

variable [QuasiSeparatedSpace S] [QuasiSeparatedSpace T] [QuasiSeparatedSpace R]
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ R)
  (ht : ∀ Y : Cover R, Finite (Fiber t Y))
  (htc : ∀ Y : Cover T, Finite (Fiber (t ≫ c) Y))
  (hs : ∀ Y : Cover S, Finite (Fiber ((t ≫ c) ≫ b) Y))
  (hd : ∀ Y : Cover S, Finite (Fiber (t ≫ (c ≫ b)) Y))
  (htor : TorsionFiniteEtaleStatement.{0})
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (huT : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(T, ⊤)))
  (huR : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(R, ⊤)))
  [hμfinS : ∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [hμetS : ∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [hμfinT : ∀ k : Index (fun _ => True), IsFinite (mu T k.val).X.hom]
  [hμetT : ∀ k : Index (fun _ => True), Etale (mu T k.val).X.hom]
  [hμfinR : ∀ k : Index (fun _ => True), IsFinite (mu R k.val).X.hom]
  [hμetR : ∀ k : Index (fun _ => True), Etale (mu R k.val).X.hom]
  (dualB : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality b X)
  (dualC : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := T),
    PositivePullbackDualData D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality c X)
  (dualD : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality (c ≫ b) X)

local notation "DataS" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
  ((t ≫ c) ≫ b) hs htor huS
local notation "indexFunctor" => hodgeLevelFunctor D C
local notation "pullB" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b compatibility h (t ≫ c) htc hs htor huS huT dualB
local notation "pullC" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability c compatibility h t ht htc htor huT huR dualC
local notation "pullD" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability (c ≫ b) compatibility h t ht hd htor huS huR dualD
local notation "moveData" => levelDataPointEq D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor huS


local notation "levelSubgroup" V => ((indexFunctor).obj V).toSubgroup
local notation "DataR" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h t ht htor huR
local notation "FrameAt" X:max s:max => Tate.WeilAdelicFrame preservation composition
  unitCoherence associativity comparison symmetry stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) s
local notation "rightAt" X:max s:max => Tate.weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) s
local notation "monS" X:max s:max hs:max => Tate.weilAdelicFrameMonodromyAction preservation
  composition unitCoherence associativity comparison symmetry stability compatibility
  rationalWeilGeometricTransport (X).hasDual (X).geometry (X).inversePoincare
  (X).evaluation (X).polarization h (X).actionObj.action A (D.harrisHodgePELForm C)
  s hs htor huS (hμfin := hμfinS) (hμet := hμetS)
local notation "commS" X:max s:max hs:max => Tate.weilAdelicFrameActionsComm preservation
  composition unitCoherence associativity comparison symmetry stability compatibility
  rationalWeilGeometricTransport (X).hasDual (X).geometry (X).inversePoincare
  (X).evaluation (X).polarization h (X).actionObj.action A (D.harrisHodgePELForm C)
  s hs htor huS (hμfin := hμfinS) (hμet := hμetS)
local notation "framePoint[" X "]" => Tate.weilAdelicFramePointEq preservation composition
  unitCoherence associativity comparison symmetry stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C)
local notation "orbitPoint[" X "]" => Tate.weilAdelicFrameRightOrbitPointEq preservation composition
  unitCoherence associativity comparison symmetry stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C)
local notation "moveFrame[" X "]" => framePoint[X] (Category.assoc t c b)
local notation "liftB" => framedSublevelPointLift D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor b (t ≫ c) hs htc huS huT dualB
local notation "liftD" => framedSublevelPointLift D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor (c ≫ b) t hd ht huS huR dualD
local notation "FixB" V:max eta:max =>
  (∀ σ : FundamentalGroup (t ≫ c) htc,
    fundamentalGroupMap b (t ≫ c) ((t ≫ c) ≫ b) rfl htc hs σ •
      RightOrbit.mk (levelSubgroup V) eta = RightOrbit.mk (levelSubgroup V) eta)
local notation "FixD" V:max X:max eta:max =>
  (∀ σ : FundamentalGroup t ht,
    fundamentalGroupMap (c ≫ b) t (t ≫ (c ≫ b)) rfl ht hd σ •
      RightOrbit.mk (levelSubgroup V) (moveFrame[X] eta) =
        RightOrbit.mk (levelSubgroup V) (moveFrame[X] eta))

/-- The direct framed lift along a composite, with its source point
presented as the successive composite. -/
def directFramedSublevelPointLift (U V : HarrisLevel D) (x : DataS U) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 (t ≫ (c ≫ b))
    letI := monS x.1 (t ≫ (c ≫ b)) hd
    letI := commS x.1 (t ≫ (c ≫ b)) hd
    ∀ (eta : FrameAt x.1 ((t ≫ c) ≫ b)), FixD V x.1 eta → DataR V := by
  let := auxiliaryStarRing D C
  intro eta hfixD
  exact liftD (moveData (Category.assoc t c b) hs hd U x) (moveFrame[x.1] eta) hfixD

local notation "directFine" => directFramedSublevelPointLift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b c compatibility h t ht hs hd htor huS huR dualD

omit [IsCMField F] [IsScalarTower ℚ F A] hμfinS hμetS in
private theorem orbitPoint_symm_mk
    (X : PositivePolarizedAction D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality (S := S))
    {s r : Spec (.of Ω) ⟶ S} (e : s = r) (V : HarrisLevel D) :
    letI := auxiliaryStarRing D C
    letI := rightAt X s
    letI := rightAt X r
    ∀ eta : FrameAt X s,
      orbitPoint[X] e.symm (levelSubgroup V)
          (RightOrbit.mk (levelSubgroup V) (framePoint[X] e eta)) =
        RightOrbit.mk (levelSubgroup V) eta := by
  subst r
  intro eta
  rfl

variable
  (addR : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := R))
local notation "relAt" => PolarizedWeilLevel.isogenySetoid preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h A (D.harrisHodgePELForm C) t ht htor huR addR
local notation "compAction" => levelDataBaseChangeCompIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability b c compatibility h t ht htc hs hd htor
  huS huT huR dualB dualC dualD
local notation "multiple" => levelDataBaseChange_comp_multiple D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b c compatibility h t ht htc hs hd htor huS huT huR dualB dualC dualD addR
local notation "sublevelComp" => levelIsoPullbackCompAtSublevel D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b c compatibility h t ht htc hs hd htor huS huT huR dualB dualC dualD addR

omit [IsCMField F] [IsScalarTower ℚ F A] in
set_option maxHeartbeats 2400000 in
/-- With a frame whose finer orbits are fixed on the relevant pullbacks,
the direct and successive representatives are rationally isogenous. -/
theorem framedSublevelPointLift_comp_related (U V : HarrisLevel D) (x : DataS U) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((t ≫ c) ≫ b)
    letI := monS x.1 ((t ≫ c) ≫ b) hs
    letI := commS x.1 ((t ≫ c) ≫ b) hs
    letI := rightAt x.1 (t ≫ (c ≫ b))
    letI := monS x.1 (t ≫ (c ≫ b)) hd
    letI := commS x.1 (t ≫ (c ≫ b)) hd
    ∀ (eta : FrameAt x.1 ((t ≫ c) ≫ b))
      (hfixB : FixB V eta) (hfixD : FixD V x.1 eta),
      (relAt ((indexFunctor).obj V)).r (directFine U V x eta hfixD)
        (pullC V (liftB x eta hfixB)) := by
  let := auxiliaryStarRing D C
  intro eta hfixB hfixD
  refine ⟨1, compAction U x, multiple U x, ?_⟩
  change sublevelComp U V x (directFine U V x eta hfixD).2 = (pullC V (liftB x eta hfixB)).2
  rw [levelIso_pullbackComp_at_sublevel]
  apply Subtype.ext
  simp only [Tate.weilAdelicLevelBaseChangeComp_val]
  let Wb := dualB x.1
  let Wd := dualD x.1
  let Wc := dualC (pullB U x).1
  let baseB := Tate.weilAdelicFrameRightOrbitBaseChange b x.1.actionObj.abelianScheme
    preservation composition unitCoherence associativity comparison symmetry stability universality
    x.1.hasDual x.1.geometry x.1.inversePoincare x.1.evaluation Wb.hasDual Wb.geometry
    Wb.inversePoincare Wb.evaluation compatibility x.1.polarization h x.1.actionObj.action A
    (D.harrisHodgePELForm C) (t ≫ c) (levelSubgroup V)
  let xb := (pullB U x).1
  let baseC := Tate.weilAdelicFrameRightOrbitBaseChange c xb.actionObj.abelianScheme
    preservation composition unitCoherence associativity comparison symmetry stability universality
    xb.hasDual xb.geometry xb.inversePoincare xb.evaluation Wc.hasDual Wc.geometry
    Wc.inversePoincare Wc.evaluation compatibility xb.polarization h xb.actionObj.action A
    (D.harrisHodgePELForm C) t (levelSubgroup V)
  let baseD := Tate.weilAdelicFrameRightOrbitBaseChange (c ≫ b) x.1.actionObj.abelianScheme
    preservation composition unitCoherence associativity comparison symmetry stability universality
    x.1.hasDual x.1.geometry x.1.inversePoincare x.1.evaluation Wd.hasDual Wd.geometry
    Wd.inversePoincare Wd.evaluation compatibility x.1.polarization h x.1.actionObj.action A
    (D.harrisHodgePELForm C) t (levelSubgroup V)
  let := rightAt x.1 ((t ≫ c) ≫ b)
  let := rightAt x.1 (t ≫ (c ≫ b))
  have hright : (pullC V (liftB x eta hfixB)).2.val =
      baseC.symm (baseB.symm (RightOrbit.mk (levelSubgroup V) eta)) := rfl
  apply baseC.injective
  apply baseB.injective
  rw [hright, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hcomp := Tate.weilAdelicFrameRightOrbitBaseChange_base_comp preservation composition
    unitCoherence associativity comparison symmetry stability x.1.hasDual x.1.geometry
    x.1.inversePoincare x.1.evaluation compatibility x.1.polarization h x.1.actionObj.action A
    (D.harrisHodgePELForm C) b c universality Wb.hasDual Wb.geometry Wb.inversePoincare
    Wb.evaluation Wd.hasDual Wd.geometry Wd.inversePoincare Wd.evaluation Wc.hasDual
    Wc.geometry Wc.inversePoincare Wc.evaluation t (levelSubgroup V)
    (directFine U V x eta hfixD).2.val
  change _ =
    orbitPoint[x.1] (Category.assoc t c b).symm (levelSubgroup V)
      (baseD (baseD.symm (RightOrbit.mk (levelSubgroup V) (moveFrame[x.1] eta)))) at hcomp
  rw [Equiv.apply_symm_apply, orbitPoint_symm_mk] at hcomp
  exact hcomp

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
