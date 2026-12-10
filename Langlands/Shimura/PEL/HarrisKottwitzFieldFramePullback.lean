import Langlands.Shimura.PEL.HarrisTaylorCMSublevelPointLift
import Langlands.Shimura.PEL.HarrisKottwitzFieldFrameClasses
import Langlands.Shimura.PEL.HarrisComplexPointClasses

/-! # Pullback of an actual Harris Tate frame -/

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

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "levelSubgroup" U => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "Hsim" => ScalarExtensionSimilitudePoints A A (Global.FiniteAdeles ℚ)
  (D.harrisHodgePELForm C)

section Orbit

variable {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
  (b : T ⟶ S)
  (t : Spec (.of Ω) ⟶ T)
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
local notation "FrameA" X:max => Tate.WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability (X).hasDual (X).geometry (X).inversePoincare
  (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) (t ≫ b)
local notation "rightA" X:max => Tate.weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) (t ≫ b)
local notation "lamBC" X:max W:max => canonicalDualValuedBaseChange b (X).actionObj.abelianScheme
  preservation composition unitCoherence associativity comparison symmetry stability
  universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation (W).hasDual
  (W).geometry (W).inversePoincare (W).evaluation (X).polarization
local notation "iBC" X:max => (rationalBaseChangeEnd b (X).actionObj.abelianScheme).comp
  (X).actionObj.action
local notation "rightb" X:max W:max => Tate.weilAdelicFrameRightAction preservation
  composition unitCoherence associativity comparison symmetry stability (W).hasDual
  (W).geometry (W).inversePoincare (W).evaluation compatibility (lamBC X W) h (iBC X) A
  (D.harrisHodgePELForm C) t
local notation "frameBC" X:max W:max => Tate.weilAdelicFrameBaseChange b (X).actionObj.abelianScheme
  preservation composition unitCoherence associativity comparison symmetry stability
  universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation (W).hasDual
  (W).geometry (W).inversePoincare (W).evaluation compatibility (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) t
local notation "orbitBC" X:max W:max => Tate.weilAdelicFrameRightOrbitBaseChange b
  (X).actionObj.abelianScheme preservation composition unitCoherence associativity comparison
  symmetry stability universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation
  (W).hasDual (W).geometry (W).inversePoincare (W).evaluation compatibility (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) t
local notation "pullData" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b compatibility h t ht hs htor huS huT dualData

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- On a representative, the pulled level orbit contains the inverse image
of any chosen source frame under the actual Tate base-change equivalence. -/
theorem levelDataBaseChange_orbit_of_frame {U : HarrisLevel D} (x : DataS U) :
    letI := auxiliaryStarRing D C
    letI := rightA x.1
    letI := rightb x.1 (dualData x.1)
    ∀ eta : FrameA x.1, RightOrbit.mk (levelSubgroup U) eta = x.2.val →
      (pullData U x).2.val = RightOrbit.mk (levelSubgroup U) ((frameBC x.1 (dualData x.1)).symm eta) := by
  let := auxiliaryStarRing D C
  let := rightA x.1
  let := rightb x.1 (dualData x.1)
  intro eta heta
  change ((orbitBC x.1 (dualData x.1)) (levelSubgroup U)).symm x.2.val = _
  rw [← heta]
  rfl

end Orbit

section Field

variable [IsAlgClosed Ω]
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  {S : Scheme.{0}} [QuasiSeparatedSpace S] (p : S ⟶ Spec (.of F))
  (q : Spec (.of Ω) ⟶ Spec (.of F)) (b : Spec (.of Ω) ⟶ S) (hb : b ≫ p = q)
  (lieS : LieBaseChangeNaturalityStatement S)
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  [hμfinS : ∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [hμetS : ∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  (dualData : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality b X)
  (addS : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S))

local notation "t" => 𝟙 (Spec (CommRingCat.of Ω))
local notation "hs" => geometricFiberFinite (t ≫ b)
local notation "ht" => geometricFiberFinite t
local notation "hT" => admissibleCMFieldBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality existence geometry q
local notation "DataS" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
  (t ≫ b) hs htor huS
local notation "Good" => PositiveObjectCondition D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "Num" => HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality L
local notation "mkS" => HarrisNumericalWeilLevel.classOf D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C p) compatibility h (t ≫ b) hs htor huS addS L p
local notation "FrameA" X:max => Tate.WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability (X).hasDual (X).geometry (X).inversePoincare
  (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) (t ≫ b)
local notation "rightA" X:max => Tate.weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability (X).hasDual (X).geometry
  (X).inversePoincare (X).evaluation compatibility (X).polarization h (X).actionObj.action A
  (D.harrisHodgePELForm C) (t ≫ b)
local notation "frameBC" X:max W:max => Tate.weilAdelicFrameBaseChange b (X).actionObj.abelianScheme
  preservation composition unitCoherence associativity comparison symmetry stability
  universality (X).hasDual (X).geometry (X).inversePoincare (X).evaluation (W).hasDual
  (W).geometry (W).inversePoincare (W).evaluation compatibility (X).polarization h
  (X).actionObj.action A (D.harrisHodgePELForm C) t
local notation "pullData" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b compatibility h t ht hs htor huS (hT).torsionUnits dualData
local notation "pullClass" => classTowerBaseChangeAlong D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor b p q (t ≫ b) t hb rfl hs ht lieS huS
  (hT).torsionUnits dualData addS (hT).pairAdditivity
local notation "fieldData" => cmFieldFrameLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
local notation "fieldClass" => cmFieldFrameClass D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h

/-- Pull back a framed polarized object to an algebraically closed field test.
The same pulled object and frame can be used at every Harris level. -/
def cmFieldPulledFrame
    (X : PositivePolarizedAction D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality (S := S))
    (W : PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality b X) :
    letI := auxiliaryStarRing D C
    FrameA X →
      Σ Y : PositivePolarizedAction D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality
        (S := Spec (CommRingCat.of Ω)),
        CMFieldWeilFrame D C preservation composition unitCoherence associativity comparison
          symmetry stability square universality compatibility h Y := by
  let := auxiliaryStarRing D C
  intro eta
  let := scalarExtensionAlgebraModule A A (Global.FiniteAdeles ℚ)
  let Y := framedPositiveActionBaseChange D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability b X W.hasDual W.geometry W.inversePoincare W.evaluation
    W.dualEndAdditivity h t ⟨eta.val⟩
  exact ⟨Y, (frameBC X W).symm eta⟩

local notation "pulledFrame" => cmFieldPulledFrame D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h b

omit [IsCMField F] [IsScalarTower ℚ F A] [IsAlgClosed Ω] hμfinS hμetS in
/-- The pulled frame is compatible with right translation by an original
Harris adelic transporter. -/
theorem cmFieldPulledFrame_translate
    (X : PositivePolarizedAction D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality (S := S))
    (W : PositivePullbackDualData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality b X) :
    letI := auxiliaryStarRing D C
    ∀ (eta : FrameA X) (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ),
      (pulledFrame X W (@right Hsim _ _ (rightA X) eta
        (D.harrisFiniteAdelicScalarExtensionContinuousEquiv
          (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C) g))).2 =
        cmFieldWeilFrameTranslate D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality compatibility h
          (pulledFrame X W eta).1 (pulledFrame X W eta).2 g := by
  let := auxiliaryStarRing D C
  intro eta g
  let u := D.harrisFiniteAdelicScalarExtensionContinuousEquiv
    (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C) g
  let Y := (pulledFrame X W eta).1
  let rightY := Tate.weilAdelicFrameRightAction preservation composition unitCoherence associativity
    comparison symmetry stability Y.hasDual Y.geometry Y.inversePoincare Y.evaluation
    compatibility Y.polarization h Y.actionObj.action A (D.harrisHodgePELForm C) t
  apply (frameBC X W).injective
  change (frameBC X W) ((frameBC X W).symm (@right Hsim _ _ (rightA X) eta u)) =
    (frameBC X W) (@right Hsim _ _ rightY ((frameBC X W).symm eta) u)
  rw [Tate.weilAdelicFrameBaseChange_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- At an algebraically closed field test, aligned pullback takes the class of a
polarized representative to the class of the pulled object with the inverse
Tate base change of its chosen frame. -/
theorem classTowerBaseChangeAlong_field_frame {U : HarrisLevel D} (x : DataS U)
    (hx : Good (D.harrisTaylorReflexStructure C p) x.1) (hn : Num p x.1) :
    letI := auxiliaryStarRing D C
    letI := rightA x.1
    letI : ∀ k : Index (fun _ => True), IsFinite (mu (Spec (CommRingCat.of Ω)) k.val).X.hom :=
      (hT).muFinite
    letI : ∀ k : Index (fun _ => True), Etale (mu (Spec (CommRingCat.of Ω)) k.val).X.hom :=
      (hT).muEtale
    ∀ eta : FrameA x.1, RightOrbit.mk (levelSubgroup U) eta = x.2.val →
      let lifted := pulledFrame x.1 (dualData x.1) eta
      ∃ (hy : Good (D.harrisTaylorReflexStructure C q) lifted.1)
        (hny : Num q lifted.1),
        (pullClass).app U (mkS x hx hn) =
          fieldClass lifted.1 htor existence geometry q hy hny lifted.2 U := by
  let := auxiliaryStarRing D C
  let := rightA x.1
  let : ∀ k : Index (fun _ => True), IsFinite (mu (Spec (CommRingCat.of Ω)) k.val).X.hom :=
    (hT).muFinite
  let : ∀ k : Index (fun _ => True), Etale (mu (Spec (CommRingCat.of Ω)) k.val).X.hom :=
    (hT).muEtale
  intro eta heta
  let y := pullData U x
  let lifted := pulledFrame x.1 (dualData x.1) eta
  obtain ⟨hy, hny, hpull⟩ := classTowerBaseChangeAlong_classOf D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor b p q hb t hs ht lieS huS (hT).torsionUnits
    dualData addS (hT).pairAdditivity x hx hn
  have hdata : y = fieldData lifted.1 htor existence geometry q lifted.2 U := by
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    apply Subtype.ext
    exact levelDataBaseChange_orbit_of_frame D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor b t hs ht huS (hT).torsionUnits dualData
      x eta heta
  refine ⟨hy, hny, hpull.trans ?_⟩
  exact numericalClassOf_congr D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor q t ht
    (hT).torsionUnits (hT).pairAdditivity hdata hy hy hny hny

end Field

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
