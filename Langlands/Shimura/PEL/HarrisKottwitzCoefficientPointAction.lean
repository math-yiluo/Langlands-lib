import Langlands.Shimura.PEL.HarrisKottwitzCoefficientPointFrame
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientSystem
import Langlands.Shimura.Coefficients.EtalePointFrameLifts
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.StrictlyHenselianSections

/-! # The coefficient action at a fixed geometric point

Evaluate the generic Harris coefficient stalk using a single frame at all
sublevels. The residual classes of the coarse monodromy element act on the
whole coefficient diagram, giving the fixed-point operator under evaluation.
-/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Geometry
open EtaleDerivedSections EtaleInverseImage EtaleFrobeniusCorrespondenceLefschetz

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
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "monAt" P:max X:max t:max => Tate.weilAdelicFrameMonodromyAction preservation
  composition unitCoherence associativity comparison symmetry stability compatibility
  rationalWeilGeometricTransport (P).hasDual (P).geometry (P).inversePoincare (P).evaluation
  (P).polarization h (P).actionObj.action A (D.harrisHodgePELForm C)
  (t).hom (t).finiteFibers htor (X).property.torsionUnits
local notation "Hsim" => ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ)
  (D.harrisHodgePELForm C)
local notation "scalarEquiv" => D.harrisFiniteAdelicScalarExtensionContinuousEquiv
  (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C)

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (U : SmallCMLevel D) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "B" => ((chosen) U).base
local notation "groups" => cmHarrisCoefficientGroups D ρ p U m hm
local notation "coefficients" => cmHarrisCoefficientDiagram D ρ p U m hm
local notation "covers" => cmHarrisCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "hCovers" => cmHarrisCoefficientEtaleDiagram_isFiniteGeometricTorsor
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid
local notation "system" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "Rcoeff" => HarrisCoefficientIntegers K p
local notation "residual" g:max => (fun i => (QuotientGroup.mk g : (groups).obj i))

/-- The compatible residual classes of one coarse element act on the
Harris coefficient diagram. -/
def cmHarrisCoefficientDeckEndomorphism (g : U.obj.subgroup) :
    (coefficients).obj ⟶ (coefficients).obj :=
  coefficientDiagramDeckEndomorphism (coefficients) (residual g)
    (fun a => cmHarrisCoefficientGroups_map_mk D ρ p U m hm a g)

local notation "deck" g:max => cmHarrisCoefficientDeckEndomorphism D U ρ p m hm g

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {β : Spec (.of Ω) ⟶ Spec (.of F)}
  (s : Spec (.of Ω) ⟶ (B).obj.left) (hs : s ≫ (B).obj.hom = β)
  (σ : Spec (.of Ω) ≅ Spec (.of Ω)) (hσ : σ.hom ≫ s = s)

local notation "cΩ" => _root_.ConnectedComponents.mk (Classical.arbitrary (Spec (.of Ω)))
local notation "c" => componentMap s cΩ
local notation "X" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B c
local notation "f" => cmHarrisPointComponentMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs
local notation "FieldBase" => cmConnectedFieldTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality β
local notation "jf" => (HarrisGeometricPoint.identity Ω).comp (f).hom.left
local notation "admissible" Y:max => componentwiseAdmissibleCMBase_of_relativeDual D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality existence geometry Y
local notation "b" => cmHarrisComponentInclusion D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality B c (admissible (X).obj)
local notation "repr" => cmHarrisFramedRepresentative D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor chosen U (admissible (X).obj) jf b
local notation "hf" => cmHarrisPointComponentMap_fixed D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality s hs σ.hom hσ
local notation "fixPoint" => (show σ.hom ≫ (jf).hom = (jf).hom from by
  change σ.hom ≫ (𝟙 _ ≫ (f).hom.left) = 𝟙 _ ≫ (f).hom.left
  simpa only [Category.id_comp] using (hf))
local notation "gamma" => pointPrecompositionAut (hs := (jf).finiteFibers) fixPoint
local notation "sectionsAt" => ((system) ⋙ inverseImage s Rcoeff) ⋙ sections (Spec (.of Ω)) Rcoeff

set_option maxHeartbeats 4200000 in
/-- The generic fixed-point operator is conjugate to the action of the
coarse monodromy element on the scalar-extended coefficient limit. The
chosen element also gives the monodromy translate of the frame. -/
def cmHarrisCoefficientPointIntertwiner (Klam : Type) [Field Klam] [Algebra Rcoeff Klam] :
    letI := auxiliaryStarRing D C
    letI := monAt (repr).1.1 X jf
    Σ g : U.obj.subgroup,
      {e : lambdaSpace Klam (sectionsAt) ≃ₗ[Klam] lambdaSpace Klam (coefficients).obj //
        gamma • (repr).2.val =
          right (G := Hsim) (repr).2.val
            (scalarEquiv (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ)) ∧
        e.toLinearMap ∘ₗ (limMap (pointSectionsPullback (system) s σ.hom hσ)).hom.baseChange Klam =
          (limMap (deck g)).hom.baseChange Klam ∘ₗ e.toLinearMap} := by
  let := auxiliaryStarRing D C
  let := monAt (repr).1.1 X jf
  let : IsStrictlyHenselianLocalRing Ω := IsStrictlyHenselianLocalRing.of_isSepClosed Ω
  let hx := (repr).2.property.2.choose
  let hn := (repr).2.property.2.choose_spec.choose
  have hclass := (repr).2.property.2.choose_spec.choose_spec
  let lifts := cmHarrisCoefficientFrameLifts D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor f q U ρ p m hm existence geometry hRigid σ hf
    (admissible (X).obj) (admissible (FieldBase).obj) b (repr).1 hx hn hclass.symm
    (repr).2.val (repr).2.property.1
  let g := lifts.1
  let l := lifts.2.val
  have hproj : ∀ i, l i ≫ ((covers).action i).V.hom = s := fun i =>
    (lifts.2.property.2.1 i).trans (cmHarrisPointComponentMap_ι D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality s hs)
  let conjugacy := Classical.indefiniteDescription _
    (pointSectionsPullback_liftEvaluation_limit (covers) (hCovers) (coefficients) s l hproj
      (fun a => lifts.2.property.2.2.1 a) Klam σ.hom hσ (residual g)
      (fun a => cmHarrisCoefficientGroups_map_mk D ρ p U m hm a g) lifts.2.property.2.2.2)
  exact ⟨g, ⟨conjugacy.val, lifts.2.property.1, conjugacy.property⟩⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
