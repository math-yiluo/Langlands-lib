import Langlands.Shimura.PEL.HarrisKottwitzPointRepresentability

/-! # Field-point classes of a compatible Tate frame -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.Tate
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
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω]

local notation "fieldScheme" => Spec (CommRingCat.of Ω)
local notation "identityPoint" => 𝟙 (Spec (CommRingCat.of Ω))
local notation "geometricPoint" =>
  (⟨Ω, 𝟙 (Spec (CommRingCat.of Ω))⟩ : HarrisGeometricPoint fieldScheme)
local notation "PolarizedObjects" => PositivePolarizedAction D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality (S := fieldScheme)
local notation "Hsim" => ScalarExtensionSimilitudePoints A A (Global.FiniteAdeles ℚ)
  (D.harrisHodgePELForm C)
local notation "scalarEquiv" =>
  D.harrisFiniteAdelicScalarExtensionContinuousEquiv
    (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C)
local notation "levelSubgroup" U:max => ((hodgeLevelFunctor D C).obj U).toSubgroup

variable (X : PositivePolarizedAction D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
  (S := Spec (CommRingCat.of Ω)))

/-- A full Weil-compatible adelic Tate frame at the identity of the field spectrum. -/
abbrev CMFieldWeilFrame : Type := by
  letI := auxiliaryStarRing D C
  exact WeilAdelicFrame preservation composition unitCoherence associativity comparison symmetry
    stability X.hasDual X.geometry X.inversePoincare X.evaluation compatibility X.polarization
    h X.actionObj.action A (D.harrisHodgePELForm C) identityPoint

local notation "Frame" => CMFieldWeilFrame D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h
local notation "rightAction" => weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability X.hasDual X.geometry
  X.inversePoincare X.evaluation compatibility X.polarization h X.actionObj.action
  A (D.harrisHodgePELForm C) identityPoint

/-- Translate a frame by an original Harris transporter via the regular-source
similitude comparison. -/
def cmFieldWeilFrameTranslate (eta : Frame X)
    (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ) : Frame X :=
  letI : StarRing A := auxiliaryStarRing D C
  letI : MulAction Hsimᵐᵒᵖ (Frame X) := rightAction
  right (G := Hsim) (X := Frame X) eta (scalarEquiv g)

variable (htor : TorsionFiniteEtaleStatement.{0})
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (p : Spec (CommRingCat.of Ω) ⟶ Spec (.of F))

local notation "hp" => admissibleCMFieldBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality existence geometry p
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "Good" => PositiveObjectCondition D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C p)
local notation "Numerical" => HarrisNumericalWeilLevel.NumericalObjectCondition D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality L p
local notation "Data" => HarrisLevelData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h identityPoint
  (geometricPoint).finiteFibers htor (hp).torsionUnits
  (hμfin := (hp).muFinite) (hμet := (hp).muEtale)
local notation "pointClasses" => cmFieldPointClassTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor existence geometry p
local notation "mkClass" => HarrisNumericalWeilLevel.classOf D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C p) compatibility h identityPoint (geometricPoint).finiteFibers htor
  (hp).torsionUnits (hμfin := (hp).muFinite) (hμet := (hp).muEtale) (hp).pairAdditivity L p

/-- Take the same frame at any level. Every orbit is fixed because the point
functor at the identity of the field spectrum has trivial automorphisms. -/
def cmFieldFrameLevelData (eta : Frame X) (U : HarrisLevel D) : Data U := by
  letI : StarRing A := auxiliaryStarRing D C
  letI : MulAction Hsimᵐᵒᵖ (Frame X) := rightAction
  refine ⟨X, ⟨RightOrbit.mk (levelSubgroup U) eta, ?_⟩⟩
  intro σ
  rw [fundamentalGroup_identity_eq_one _ σ, one_smul]

local notation "frameData" => cmFieldFrameLevelData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h X htor existence geometry p

/-- The class of a single frame and polarized object at any original Harris level. -/
def cmFieldFrameClass (hx : Good X) (hn : Numerical X) (eta : Frame X) (U : HarrisLevel D) :
    (pointClasses).obj U :=
  mkClass (frameData eta U) hx hn

local notation "frameClass" => cmFieldFrameClass D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h X htor existence geometry p
local notation "translateFrame" => cmFieldWeilFrameTranslate D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h X

/-- A level transporter sends the class of a frame to the class of its right
translate, with the original element of that transporter. -/
theorem cmFieldFrameClass_map (hx : Good X) (hn : Numerical X)
    (eta : Frame X) {U V : HarrisLevel D} (k : U ⟶ V) :
    (pointClasses).map k (frameClass hx hn eta U) =
      frameClass hx hn (translateFrame eta k.element) V :=
  rfl

/-- Forgetting a finer orbit of a frame gives the coarser orbit of that frame. -/
theorem cmFieldFrameClass_inclusion (hx : Good X) (hn : Numerical X)
    (eta : Frame X) {U V : HarrisLevel D} (hle : U.subgroup ≤ V.subgroup) :
    (pointClasses).map (CompactOpenLevel.inclusion hle) (frameClass hx hn eta U) =
      frameClass hx hn eta V := by
  rw [cmFieldFrameClass_map]
  let : StarRing A := auxiliaryStarRing D C
  let : MulAction Hsimᵐᵒᵖ (Frame X) := rightAction
  change frameClass hx hn (right (G := Hsim) (X := Frame X) eta (scalarEquiv 1)) V = _
  rw [map_one, right_one]

/-- Each pointed normalized class can be taken from a single frame of an
actual representative that satisfies the determinant and numerical conditions. -/
theorem exists_cmFieldFrameClass {U : HarrisLevel D} (q : (pointClasses).obj U) :
    ∃ (Y : PolarizedObjects) (hy : Good Y) (hn : Numerical Y) (eta : Frame Y),
      cmFieldFrameClass D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h Y htor existence geometry p
        hy hn eta U = q := by
  obtain ⟨x, hx, hn, rfl⟩ := HarrisNumericalWeilLevel.classOf_surjective D C hΦ
    preservation composition unitCoherence associativity comparison symmetry stability
    square universality (D.harrisTaylorReflexStructure C p) compatibility h identityPoint
    (geometricPoint).finiteFibers htor (hp).torsionUnits
    (hμfin := (hp).muFinite) (hμet := (hp).muEtale)
    (hp).pairAdditivity L p q
  obtain ⟨eta, heta⟩ := Quotient.exists_rep x.2.val
  refine ⟨x.1, hx, hn, eta, ?_⟩
  have hdata : cmFieldFrameLevelData D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h
      x.1 htor existence geometry p eta U = x := by
    refine Sigma.ext (by rfl) ?_
    exact heq_of_eq (Subtype.ext heta)
  change mkClass (cmFieldFrameLevelData D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h
    x.1 htor existence geometry p eta U) hx hn = mkClass x hx hn
  congr

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
