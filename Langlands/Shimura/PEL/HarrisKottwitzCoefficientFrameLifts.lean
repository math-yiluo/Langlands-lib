import Langlands.Shimura.PEL.HarrisKottwitzFieldSublevelDeck
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientSchemes

/-! # Framed lifts along the Harris coefficient tower -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option hygiene false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry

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

local notation "Bases" => AdmissibleCMBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "componentwise" => ComponentwiseAdmissibleCMBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "asDis" X:max hX:max => (⟨(X).obj, hX⟩ : DisBases)
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "rightAt" P:max s:max => Tate.weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability (P).hasDual (P).geometry
  (P).inversePoincare (P).evaluation compatibility (P).polarization h (P).actionObj.action A
  (D.harrisHodgePELForm C) s
local notation "FrameAt" P:max s:max => Tate.WeilAdelicFrame preservation composition
  unitCoherence associativity comparison symmetry stability (P).hasDual (P).geometry
  (P).inversePoincare (P).evaluation compatibility (P).polarization h (P).actionObj.action A
  (D.harrisHodgePELForm C) s
local notation "monAt" P:max X:max t:max => Tate.weilAdelicFrameMonodromyAction preservation
  composition unitCoherence associativity comparison symmetry stability compatibility
  rationalWeilGeometricTransport (P).hasDual (P).geometry (P).inversePoincare (P).evaluation
  (P).polarization h (P).actionObj.action A (D.harrisHodgePELForm C)
  (t).hom (t).finiteFibers htor (X).property.torsionUnits
local notation "DataAt" X:max t:max => HarrisLevelData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h
  (t).hom (t).finiteFibers htor (X).property.torsionUnits
local notation "Good" X:max => PositiveObjectCondition D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C (X).obj.hom)
local notation "Numerical" X:max => HarrisNumericalWeilLevel.NumericalObjectCondition D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality L (X).obj.hom

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {β : Spec (.of Ω) ⟶ Spec (.of F)}

local notation "FieldBase" => cmConnectedFieldTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality β
local notation "j" => HarrisGeometricPoint.identity Ω
local notation "DataField" => HarrisLevelData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h
  (j).hom (j).finiteFibers htor (FieldBase).property.torsionUnits
  (hμfin := (FieldBase).property.muFinite) (hμet := (FieldBase).property.muEtale)

variable {X : Bases} (f : FieldBase ⟶ X)

local notation "jf" => (j).comp f.hom.left
local notation "levelSubgroup" U:max => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "Hsim" => ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ)
  (D.harrisHodgePELForm C)
local notation "scalarEquiv" => D.harrisFiniteAdelicScalarExtensionContinuousEquiv
  (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C)

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)

local notation "fieldSublevel" => cmFieldFramedSublevelLift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor f
local notation "fieldMap" R:max => representedCMFieldFramedSublevelMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor f R
local notation "baseTower" => representedCMBaseTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R
local notation "pointedEquiv" R:max => representedCMPointedHomEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R
local notation "classAt" X:max t:max => HarrisNumericalWeilLevel.classOf D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C (X).obj.hom) compatibility h (t).hom (t).finiteFibers htor
  (X).property.torsionUnits (X).property.pairAdditivity L (X).obj.hom

/-- Every geometric-field frame representing the coarse orbit gives a finer
represented lift, with its positivity and numerical conditions. -/
theorem exists_cmFieldFramedSublevelMap {U V : SmallCMLevel D}
    (hle : V.obj.subgroup ≤ U.obj.subgroup)
    (hX : componentwise X.obj) (hField : componentwise (FieldBase).obj)
    (b : asDis X hX ⟶ (R U).base) (x : (DataAt X jf) U.obj)
    (hx : (Good X) x.1) (hn : (Numerical X) x.1)
    (hclass : (pointedEquiv R) U hX jf b = (classAt X jf) x hx hn) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((jf).hom)
    ∀ eta : FrameAt x.1 ((jf).hom),
      RightOrbit.mk (levelSubgroup U.obj) eta = x.2.val →
      let y : DataField V.obj := fieldSublevel x eta
      ∃ (hy : (Good FieldBase) y.1) (hny : (Numerical FieldBase) y.1),
        (fieldMap R) V hField x eta hy hny ≫ (baseTower).map (smallCMInclusion D hle) =
          (ObjectProperty.homMk f.hom : asDis FieldBase hField ⟶ asDis X hX) ≫ b := by
  let := auxiliaryStarRing D C
  let := rightAt x.1 ((jf).hom)
  intro eta heta y
  obtain ⟨hy, hny, k, hk, hkclass⟩ :=
    exists_representedCMFramedSublevelMap D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor R (T := FieldBase) j f hle hX hField b x hx hn
      hclass eta heta (by
        intro delta
        have hδ : delta = 1 :=
          @Subsingleton.elim _ (cmIdentityPoint_fundamentalGroup_subsingleton Ω) delta 1
        rw [hδ, map_one, one_smul])
  have he : (fieldMap R) V hField x eta hy hny = k := by
    apply ((pointedEquiv R) V hField j).injective
    rw [representedCMFieldFramedSublevelMap, representedCMFramedSublevelMap,
      Equiv.apply_symm_apply, hkclass]
    rfl
  exact ⟨hy, hny, (congrArg (fun a => a ≫ (baseTower).map (smallCMInclusion D hle)) he).trans hk⟩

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
local notation "Vcoeff" k:max => cmHarrisCoefficientLevel D ρ p U m hm k
local notation "hcoeff" k:max => cmHarrisCoefficientLevel_le D ρ p U m hm k
local notation "hincl" a:max => cmHarrisCoefficientLevel_antitone D ρ p U m hm (leOfHom (a).unop)
local notation "etaleDiagram" => cmHarrisCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid

variable (σ : Spec (.of Ω) ≅ Spec (.of Ω))
  (hf : σ.hom ≫ f.hom.left = f.hom.left)

local notation "fixPoint" => (show σ.hom ≫ (jf).hom = (jf).hom from by
  change σ.hom ≫ (𝟙 _ ≫ f.hom.left) = 𝟙 _ ≫ f.hom.left
  simpa only [Category.id_comp] using hf)
local notation "gamma" => pointPrecompositionAut (hs := (jf).finiteFibers) fixPoint

set_option maxHeartbeats 3200000 in
/-- A fixed geometric coarse point with a framed representative gives compatible
lifts to the coefficient tower. One coarse element gives the deck correction
to field precomposition at every exponent. -/
def cmHarrisCoefficientFrameLifts
    (hX : componentwise X.obj) (hField : componentwise (FieldBase).obj)
    (b : asDis X hX ⟶ (chosen U).base) (x : (DataAt X jf) U.obj)
    (hx : (Good X) x.1) (hn : (Numerical X) x.1)
    (hclass : (pointedEquiv chosen) U hX jf b = (classAt X jf) x hx hn) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((jf).hom)
    letI := monAt x.1 X jf
    ∀ eta : FrameAt x.1 ((jf).hom),
      RightOrbit.mk (levelSubgroup U.obj) eta = x.2.val →
      Σ g : U.obj.subgroup,
        {l : ∀ i, Spec (.of Ω) ⟶ ((etaleDiagram).action i).V.left //
          gamma • eta =
            right (G := Hsim) eta (scalarEquiv (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ)) ∧
          (∀ i, l i ≫ ((etaleDiagram).action i).V.hom = f.hom.left ≫ b.hom.left) ∧
          (∀ {i i' : ℕᵒᵖ} (a : i ⟶ i'), l i ≫ ((etaleDiagram).obj.map a).left = l i') ∧
          (∀ i, σ.hom ≫ l i ≫ ((etaleDiagram).ρ i (QuotientGroup.mk g)).asHom.left = l i)} := by
  let := auxiliaryStarRing D C
  let := rightAt x.1 ((jf).hom)
  let := monAt x.1 X jf
  intro eta heta
  have hβ : σ.hom ≫ β = β := by
    have hw : f.hom.left ≫ X.obj.hom = β := Over.w f.hom
    rw [← hw, ← Category.assoc, hf]
  let g := cmFieldFrameMonodromyLevelElement D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality compatibility h htor
    f x gamma eta heta
  choose hy hny hl using fun i : ℕᵒᵖ =>
    exists_cmFieldFramedSublevelMap D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor f chosen (hcoeff i.unop) hX hField b x hx hn hclass eta heta
  let l (i : ℕᵒᵖ) : Spec (.of Ω) ⟶ ((etaleDiagram).action i).V.left :=
    ((fieldMap chosen) (Vcoeff i.unop) hField x eta (hy i) (hny i)).hom.left
  refine ⟨g.val, ⟨l, g.property, ?_, ?_, ?_⟩⟩
  · intro i
    exact congrArg (fun a => a.hom.left) (hl i)
  · intro i i' a
    have h := representedCMFramedSublevelMap_comp_inclusion D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor f chosen (hincl a) hField x eta (hy i) (hny i)
    exact congrArg (fun a => a.hom.left) h
  · intro i
    have h := representedCMFramedSublevelMap_precomp_comp_deck D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor f chosen σ hβ hf (hcoeff i.unop)
      hField x g.val eta g.property (hy i) (hny i)
    exact congrArg (fun a => a.hom.left) h

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

