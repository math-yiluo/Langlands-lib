import Langlands.Shimura.PEL.HarrisKottwitzFieldFramePullback

/-! # Framed sublevel lifting for Harris CM representatives -/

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
  {Ω : Type} [Field Ω]
  (htor : TorsionFiniteEtaleStatement.{0})

variable {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
  (b : T ⟶ S) (t : Spec (.of Ω) ⟶ T)
  (hs : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y))
  (ht : ∀ Y : Cover T, Finite (Fiber t Y))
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

local notation "DataS" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
  (t ≫ b) hs htor huS
local notation "DataT" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
  t ht htor huT
local notation "levelSubgroup" U => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "Hsim" =>
  ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ) (D.harrisHodgePELForm C)

local notation "geo" => rationalWeilGeometricTransport

local notation "FrameA" X:max => Tate.WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability (X).hasDual (X).geometry (X).inversePoincare
  (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) (t ≫ b)
local notation "rightA" X:max => Tate.weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) (t ≫ b)
local notation "monA" X:max => Tate.weilAdelicFrameMonodromyAction preservation composition
  unitCoherence associativity comparison symmetry stability compatibility
  geo (X).hasDual (X).geometry (X).inversePoincare
  (X).evaluation (X).polarization h (X).actionObj.action A (D.harrisHodgePELForm C)
  (t ≫ b) hs htor huS (hμfin := hμfinS) (hμet := hμetS)
local notation "commA" X:max => Tate.weilAdelicFrameActionsComm preservation composition
  unitCoherence associativity comparison symmetry stability compatibility
  geo (X).hasDual (X).geometry (X).inversePoincare
  (X).evaluation (X).polarization h (X).actionObj.action A (D.harrisHodgePELForm C)
  (t ≫ b) hs htor huS (hμfin := hμfinS) (hμet := hμetS)
local notation "lamBC" X:max W:max => canonicalDualValuedBaseChange b (X).actionObj.abelianScheme
  preservation composition unitCoherence associativity comparison symmetry stability
  universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation (W).hasDual
  (W).geometry (W).inversePoincare (W).evaluation (X).polarization
local notation "iBC" X:max => (rationalBaseChangeEnd b (X).actionObj.abelianScheme).comp
  (X).actionObj.action
local notation "Frameb" X:max W:max => Tate.WeilAdelicFrame preservation composition
  unitCoherence associativity comparison symmetry stability (W).hasDual (W).geometry
  (W).inversePoincare (W).evaluation compatibility (lamBC X W) h (iBC X) A
  (D.harrisHodgePELForm C) t
local notation "rightb" X:max W:max => Tate.weilAdelicFrameRightAction preservation
  composition unitCoherence associativity comparison symmetry stability (W).hasDual
  (W).geometry (W).inversePoincare (W).evaluation compatibility (lamBC X W) h (iBC X) A
  (D.harrisHodgePELForm C) t
local notation "monb" X:max W:max => Tate.weilAdelicFrameMonodromyAction preservation
  composition unitCoherence associativity comparison symmetry stability compatibility
  geo (W).hasDual (W).geometry (W).inversePoincare (W).evaluation (lamBC X W) h (iBC X) A
  (D.harrisHodgePELForm C) t ht htor huT (hμfin := hμfinT) (hμet := hμetT)
local notation "commb" X:max W:max => Tate.weilAdelicFrameActionsComm preservation
  composition unitCoherence associativity comparison symmetry stability compatibility
  geo (W).hasDual (W).geometry (W).inversePoincare (W).evaluation (lamBC X W) h (iBC X) A
  (D.harrisHodgePELForm C) t ht htor huT (hμfin := hμfinT) (hμet := hμetT)
local notation "frameBC" X:max W:max => Tate.weilAdelicFrameBaseChange b (X).actionObj.abelianScheme
  preservation composition unitCoherence associativity comparison symmetry stability
  universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation (W).hasDual
  (W).geometry (W).inversePoincare (W).evaluation compatibility (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) t
local notation "frameRight" X:max W:max => Tate.weilAdelicFrameBaseChange_right b
  (X).actionObj.abelianScheme preservation composition unitCoherence associativity comparison
  symmetry stability universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation
  (W).hasDual (W).geometry (W).inversePoincare (W).evaluation compatibility (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) t
local notation "frameMon" X:max W:max => Tate.weilAdelicFrameBaseChange_monodromy b
  (X).actionObj.abelianScheme preservation composition unitCoherence associativity comparison
  symmetry stability universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation
  (W).hasDual (W).geometry (W).inversePoincare (W).evaluation compatibility (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) t ht hs htor huS huT
  (hμfin := hμfinS) (hμet := hμetS) (hμfin' := hμfinT) (hμet' := hμetT)
local notation "orbitBC" X:max W:max => Tate.weilAdelicFrameRightOrbitBaseChange b
  (X).actionObj.abelianScheme preservation composition unitCoherence associativity comparison
  symmetry stability universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation
  (W).hasDual (W).geometry (W).inversePoincare (W).evaluation compatibility (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) t
local notation "pullData" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b compatibility h t ht hs htor huS huT dualData

/-- Pull back a Harris representative and give it the smaller-level orbit of the
pulled frame, when that orbit is fixed by the monodromy of the new base. -/
def framedSublevelPointLift {U U' : HarrisLevel D} (x : DataS U) :
    letI := auxiliaryStarRing D C
    letI := rightA x.1
    letI := monA x.1
    letI := commA x.1
    ∀ eta : FrameA x.1,
      (∀ σ : FundamentalGroup t ht,
        fundamentalGroupMap b t (t ≫ b) rfl ht hs σ • RightOrbit.mk (levelSubgroup U') eta =
          RightOrbit.mk (levelSubgroup U') eta) → DataT U' := by
  let := auxiliaryStarRing D C
  intro eta hfix
  let W := dualData x.1
  let := rightb x.1 W
  let := rightA x.1
  let := monb x.1 W
  let := monA x.1
  let := commb x.1 W
  let := commA x.1
  let orbit := (orbitBC x.1 W) (levelSubgroup U')
  let q' : RightOrbit (Frameb x.1 W) (levelSubgroup U') :=
    orbit.symm (RightOrbit.mk (levelSubgroup U') eta)
  refine ⟨(pullData U x).1, ⟨q', ?_⟩⟩
  intro σ
  apply orbit.injective
  change RightOrbit.map (levelSubgroup U') (frameBC x.1 W) (frameRight x.1 W) (σ • q') = orbit q'
  rw [RightOrbit.map_smul (levelSubgroup U')
    (fundamentalGroupMap b t (t ≫ b) rfl ht hs) (frameBC x.1 W) (frameRight x.1 W)
    (frameMon x.1 W)]
  change fundamentalGroupMap b t (t ≫ b) rfl ht hs σ • orbit q' = orbit q'
  simpa only [q', Equiv.apply_symm_apply] using hfix σ

local notation "liftData" => framedSublevelPointLift D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor b t hs ht huS huT dualData

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The sublevel orbit is represented by the inverse image of the specified frame
under the Tate base-change equivalence. -/
theorem framedSublevelPointLift_orbit {U U' : HarrisLevel D} (x : DataS U) :
    letI := auxiliaryStarRing D C
    letI := rightA x.1
    letI := monA x.1
    letI := commA x.1
    letI := rightb x.1 (dualData x.1)
    ∀ (eta : FrameA x.1)
      (hfix : ∀ σ : FundamentalGroup t ht,
        fundamentalGroupMap b t (t ≫ b) rfl ht hs σ • RightOrbit.mk (levelSubgroup U') eta =
          RightOrbit.mk (levelSubgroup U') eta),
      (show DataT U' from liftData x eta hfix).2.val =
        RightOrbit.mk (levelSubgroup U') ((frameBC x.1 (dualData x.1)).symm eta) :=
  fun _ _ => rfl

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- Forgetting the finer level recovers the pulled representative when the
original level orbit contains the specified frame. -/
theorem framedSublevelPointLift_forget {U U' : HarrisLevel D}
    (hle : U'.subgroup ≤ U.subgroup) (x : DataS U) :
    letI := auxiliaryStarRing D C
    letI := rightA x.1
    letI := monA x.1
    letI := commA x.1
    ∀ (eta : FrameA x.1), RightOrbit.mk (levelSubgroup U) eta = x.2.val →
      ∀ (hfix : ∀ σ : FundamentalGroup t ht,
        fundamentalGroupMap b t (t ≫ b) rfl ht hs σ • RightOrbit.mk (levelSubgroup U') eta =
          RightOrbit.mk (levelSubgroup U') eta),
        HarrisNumericalWeilLevel.mapRepresentative D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality compatibility h
          t ht htor huT (CompactOpenLevel.inclusion hle) (liftData x eta hfix) = pullData U x := by
  let := auxiliaryStarRing D C
  intro eta heta hfix
  let W := dualData x.1
  let := rightb x.1 W
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  change RightOrbit.translate (G := Hsim)
      ((hodgeLevelFunctor D C).map (CompactOpenLevel.inclusion hle)).element
      ((hodgeLevelFunctor D C).map (CompactOpenLevel.inclusion hle)).respects
      (RightOrbit.mk (levelSubgroup U') ((frameBC x.1 W).symm eta)) = (pullData U x).2.val
  rw [levelDataBaseChange_orbit_of_frame D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor b t hs ht huS huT dualData x eta heta]
  rw [RightOrbit.translate_mk, hodgeLevelFunctor_map_element]
  congr 1
  rw [show (CompactOpenLevel.inclusion hle).element = 1 from rfl, map_one, right_one]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
