import Langlands.AbelianScheme.Tate.WeilFramePrecomposition
import Langlands.Shimura.PEL.HarrisKottwitzFramedSublevelFixedPoint

/-! # Field automorphisms acting on framed Harris sublevel lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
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
local notation "duals" => unpointedPullbackDualData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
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
local notation "commAt" P:max X:max t:max => Tate.weilAdelicFrameActionsComm preservation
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
local notation "sublevel" U:max V:max => framedSublevelPointLift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor f.hom.left (j).hom
  (jf).finiteFibers (j).finiteFibers X.property.torsionUnits (FieldBase).property.torsionUnits
  (hμfinT := (FieldBase).property.muFinite) (hμetT := (FieldBase).property.muEtale)
  (duals f) (U := U) (U' := V)

/-- Every finer orbit of a pulled frame gives a level structure over the
algebraically closed field. -/
def cmFieldFramedSublevelLift {U V : HarrisLevel D} (x : (DataAt X jf) U) :
    letI := auxiliaryStarRing D C
    FrameAt x.1 ((jf).hom) → DataField V := by
  let := auxiliaryStarRing D C
  let := rightAt x.1 ((jf).hom)
  let := monAt x.1 X jf
  let := commAt x.1 X jf
  intro eta
  refine (sublevel U V) x eta ?_
  intro δ
  have hδ : δ = 1 := @Subsingleton.elim _ (cmIdentityPoint_fundamentalGroup_subsingleton Ω) δ 1
  rw [hδ, map_one, one_smul]

variable (σ : Spec (.of Ω) ≅ Spec (.of Ω)) (hβ : σ.hom ≫ β = β)
  (hf : σ.hom ≫ f.hom.left = f.hom.left)

local notation "g" => (ObjectProperty.homMk (Over.homMk σ.hom hβ) : FieldBase ⟶ FieldBase)
local notation "jg" => (j).comp σ.hom
local notation "jgf" => (jg).comp f.hom.left
local notation "jfg" => (j).comp (g ≫ f).hom.left
local notation "path" => fiberFunctorPointIso (hs := (j).finiteFibers) (ht := (jg).finiteFibers)
  (fieldIdentityPrecompositionIso σ)
local notation "fixBase" => (show g ≫ f = f from by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact hf)
local notation "fixPoint" => (show σ.hom ≫ (jf).hom = (jf).hom from by
  change σ.hom ≫ (𝟙 _ ≫ f.hom.left) = 𝟙 _ ≫ f.hom.left
  simpa only [Category.id_comp] using hf)

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- At the identity field point, transport around a field automorphism fixing the
coarse point is precisely the monodromy of precomposition by that automorphism. -/
theorem cmFrameTransportAtFixedPoint_identity
    (P : PositivePolarizedAction D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality (S := X.obj.left)) :
    letI := auxiliaryStarRing D C
    letI := monAt P X jf
    ∀ eta : FrameAt P ((jf).hom),
      cmFrameTransportAtFixedPoint D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h htor
        f g j fixBase path P eta =
        (pointPrecompositionAut (hs := (jf).finiteFibers) fixPoint) • eta := by
  let := auxiliaryStarRing D C
  let := monAt P X jf
  intro eta
  unfold cmFrameTransportAtFixedPoint
  rw [pathPushforward_fiberFunctorPointIso]
  exact Tate.weilAdelicFramePointEq_transport_precomposition preservation composition unitCoherence
    associativity comparison symmetry stability compatibility rationalWeilGeometricTransport
    P.hasDual P.geometry P.inversePoincare P.evaluation P.polarization h P.actionObj.action A
    (D.harrisHodgePELForm C) htor X.property.torsionUnits fixPoint _
    ((Over.map f.hom.left).mapIso (fieldIdentityPrecompositionIso σ)) rfl eta

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)

local notation "fieldSublevel" => cmFieldFramedSublevelLift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor f
local notation "representedLift" => representedCMFramedSublevelMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R (T := FieldBase) j

set_option maxHeartbeats 3200000 in
/-- Precomposing a represented finer-level point at the field test is the
represented lift of the frame acted on by precomposition monodromy. -/
theorem representedCMFramedSublevelMap_precomp_fieldAutomorphism {U V : SmallCMLevel D}
    (hField : componentwise (FieldBase).obj) (x : (DataAt X jf) U.obj) :
    letI := auxiliaryStarRing D C
    letI := monAt x.1 X jf
    ∀ eta : FrameAt x.1 ((jf).hom),
      let y : DataField V.obj := fieldSublevel x eta
      let eta' := (pointPrecompositionAut (hs := (jf).finiteFibers) fixPoint) • eta
      let y' : DataField V.obj := fieldSublevel x eta'
      ∀ (hy : (Good FieldBase) y.1) (hny : (Numerical FieldBase) y.1),
        (ObjectProperty.homMk (g).hom : asDis FieldBase hField ⟶ asDis FieldBase hField) ≫
            representedLift V hField y hy hny =
          representedLift V hField y' hy hny := by
  let := auxiliaryStarRing D C
  let := rightAt x.1 ((jf).hom)
  let := monAt x.1 X jf
  let := commAt x.1 X jf
  let := rightAt x.1 ((jgf).hom)
  let := monAt x.1 X jgf
  let := commAt x.1 X jgf
  let := rightAt x.1 ((jfg).hom)
  let := monAt x.1 X jfg
  let := commAt x.1 X jfg
  have hid (δ : FundamentalGroup (j).hom (j).finiteFibers) : δ = 1 :=
    @Subsingleton.elim _ (cmIdentityPoint_fundamentalGroup_subsingleton Ω) δ 1
  have htrivial : Subsingleton (FundamentalGroup (jg).hom (jg).finiteFibers) :=
    (pathConjugation path).symm.injective.subsingleton
  intro eta y eta' y' hy hny
  have hframe := cmFrameTransportAtFixedPoint_identity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h htor
    f σ hβ hf x.1 eta
  have he := representedCMFramedSublevelMap_precomp_fixed D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor R f g j (U := U) (V := V) hField fixBase path x eta
    (fun δ => by rw [hid δ, map_one, one_smul])
    (fun δ => by rw [@Subsingleton.elim _ htrivial δ 1, map_one, one_smul])
    (fun δ => by rw [hid δ, map_one, one_smul])
    (fun δ => by rw [hid δ, map_one, one_smul]) hy hny
  simpa only [y, y', eta', cmFieldFramedSublevelLift, hframe] using he

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
