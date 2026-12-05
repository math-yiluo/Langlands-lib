import Langlands.Shimura.PEL.HarrisTaylorCMTangentMarked
import Langlands.Shimura.PEL.HarrisTaylorCMMarkedHodgeFibre
import Langlands.Shimura.PEL.PolarizedWeilConstantHodgeGraphs
import Langlands.Shimura.PEL.HarrisTaylorCMFieldHodgeLie
import Langlands.LinearAlgebra.FiniteCoefficientRosatiGraphs
import Langlands.Algebra.RosatiSymmetricFormsEquiv
import Langlands.AbelianScheme.PolarizedFiniteLevel.PoincareTensorQuotient

/-! # Graph coordinates for the actual Harris first-order fibres -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.PolarizedWeilLevel

open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.AffineCechDeRham Langlands.AlgebraicGeometry.FirstOrderLifts
open Langlands.LinearAlgebra Langlands.LinearAlgebra.SquareZeroGraphPairing
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

section ConstantGraphs

variable (P₀ : Prerequisites.{0}) {D₀ : Type} [Ring D₀] [Algebra ℚ D₀] [StarRing D₀]
  {κ₀ : Type} [Field κ₀] [Algebra ℚ κ₀]
  (Y₀ : PolarizedAction P₀.preservation P₀.composition P₀.unitCoherence
    P₀.associativity P₀.comparison P₀.symmetry P₀.stability P₀.square P₀.universality
    (Spec (.of κ₀)) D₀)
  (U₀ : Scheme.AffineOpenCover.{0} Y₀.actionObj.abelianScheme.X.left) [Finite U₀.I₀]
  (β₀ : U₀.I₀ → U₀.I₀)
  (hβ₀ : ∀ i, coverOpens U₀ i ≤ ι[Y₀.actionObj.abelianScheme.X].left ⁻¹ᵁ coverOpens U₀ (β₀ i))
  (hInv₀ : Function.Involutive β₀)
  {Q₀ : Submodule κ₀ (H1 Y₀.actionObj.abelianScheme.X.hom U₀)}
  (hQ₀ : IsCompl (hodgeF1 Y₀.actionObj.abelianScheme.X.hom U₀) Q₀)
  [Module.Finite κ₀ (hodgeF1 Y₀.actionObj.abelianScheme.X.hom U₀)] (n₀ : ℕ)
  {dual₀ : ArtinianPoincareDualFamily (R := TrivSqZeroExt κ₀ (Fin n₀ → κ₀)) P₀}
  (tens₀ : ArtinianPoincareTensorFamily P₀ dual₀)
  (htens₀ : tens₀.Perfect (TrivSqZeroExt.kerIdeal κ₀ (Fin n₀ → κ₀)))
  (hHodge₀ : tens₀.HodgeCompatible (TrivSqZeroExt.kerIdeal κ₀ (Fin n₀ → κ₀)))
  (hSwap₀ : tens₀.PolarizationSwap (TrivSqZeroExt.kerIdeal κ₀ (Fin n₀ → κ₀))
    (kerIdeal_mul_self κ₀ n₀))
  (hMark₀ : tens₀.MarkingCompatible (TrivSqZeroExt.kerIdeal κ₀ (Fin n₀ → κ₀))
    (kerIdeal_mul_self κ₀ n₀))

/-- The submodule of polarized graph parameters of a constant polarized
field reference: the codomain of `constantPolarizedHodgeGraphEquiv`, written
once for an arbitrary prerequisite bundle. -/
abbrev constantPolarizedGraphs (naturality : DualAbelianBaseChangeNaturalityStatement.{0}) :=
  polarizedGraphSubmodule (I := Fin n₀ → κ₀)
    (constantPolarizedCross P₀ Y₀ U₀ β₀ hβ₀ hInv₀ hQ₀ n₀ tens₀ htens₀ hHodge₀ hSwap₀ hMark₀
      naturality)
    (fun a => liftedHodgeRationalPullback (I := (⊥ : Ideal κ₀)) (Ideal.bot_mul ⊥) U₀ U₀
      (Y₀.actionObj.action a).asHom)

/-- The graph coordinates of a constant polarized field reference, written
once for an arbitrary prerequisite bundle. -/
abbrev constantPolarizedCoordinates :=
  constantHodgeGraphEquiv Y₀.actionObj.abelianScheme U₀ β₀ hβ₀ hInv₀ hQ₀ n₀

set_option maxHeartbeats 400000 in
/-- The polarized graph parameter of a step is its graph coordinate. -/
theorem constantPolarizedHodgeGraphEquiv_val
    (naturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (hFun : tens₀.DualEndomorphismCompatible (TrivSqZeroExt.kerIdeal κ₀ (Fin n₀ → κ₀))
      (kerIdeal_mul_self κ₀ n₀)) (x) :
    (constantPolarizedHodgeGraphEquiv P₀ Y₀ U₀ β₀ hβ₀ hInv₀ hQ₀ n₀ tens₀ htens₀ hHodge₀ hSwap₀
      hMark₀ naturality hFun x).val =
      constantPolarizedCoordinates P₀ Y₀ U₀ β₀ hβ₀ hInv₀ hQ₀ n₀ x.val :=
  rfl

end ConstantGraphs

end Langlands.Shimura.PEL.PolarizedWeilLevel

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.CategoryTheory.RigidMarkedFibre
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

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.FirstOrderLifts Langlands.LinearAlgebra
open Langlands.LinearAlgebra.SquareZeroTensorGraph Langlands.LinearAlgebra.SquareZeroGraphPairing
open Langlands.Algebra.RosatiSymmetric Langlands.Shimura.PEL.PolarizedWeilLevel

set_option quotPrecheck false
set_option maxHeartbeats 1200000

local notation "G" => CMPointedLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "pullG" => cmPointedLevelGroupoidPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "P" => Prerequisites.mk preservation square universality stability composition
  unitCoherence associativity comparison symmetry dualAbelianBaseChange polarizationStability
local notation "fieldTest" => cmFieldPointedTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderTest" => cmFirstOrderPointedTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderPoint" => cmFirstOrderPointedPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality

variable {κ : Type} [Field κ] [Algebra ℚ κ] (γ₀ : Spec (.of κ) ⟶ Spec (.of F))
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Spec (.of κ))
  (K : HarrisLevel D)
  (Y : CMPointedLevelGroupoid D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor
    (cmFieldPointedTest D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality κ γ₀ z) K)

local notation "FTest" => fieldTest κ γ₀ z
local notation "OTest" k => orderTest κ γ₀ z k
local notation "pt" k => orderPoint κ γ₀ z k
local notation "reduceG" k => pullG (pt k) K
local notation "M" k => MarkedClasses (reduceG k) Y
local notation "starA" => auxiliaryStarRing D C

/-- The field-level object with its base written as the spectrum of the
residue field, as in the marked Hodge fibre. -/
abbrev cmFieldLevelObject :
    letI : ∀ r : Index (fun _ => True), IsFinite (mu (Spec (.of κ)) r.val).X.hom :=
      (FTest).property.muFinite
    letI : ∀ r : Index (fun _ => True), Etale (mu (Spec (.of κ)) r.val).X.hom :=
      (FTest).property.muEtale
    CMLevelGroupoid D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality compatibility h htor (S := Spec (.of κ)) (FTest).obj.right.hom
      (FTest).obj.hom (FTest).property.finiteFibers (FTest).property.torsionUnits
      (FTest).property.pairAdditivity K := Y

local notation "fieldObj" => cmFieldLevelObject D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor γ₀ z K Y

/-- The polarized representative of the field-level object, over the
spectrum of the residue field. -/
abbrev cmFieldRepresentative :=
  letI := auxiliaryStarRing D C
  letI : ∀ r : Index (fun _ => True), IsFinite (mu (Spec (.of κ)) r.val).X.hom :=
    (FTest).property.muFinite
  letI : ∀ r : Index (fun _ => True), Etale (mu (Spec (.of κ)) r.val).X.hom :=
    (FTest).property.muEtale
  (fieldObj).obj.representative.1

local notation "Yₜ" => cmFieldRepresentative D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor γ₀ z K Y
local notation "Bκ" => (letI := auxiliaryStarRing D C; (Yₜ).actionObj.abelianScheme)

variable (U : letI := auxiliaryStarRing D C
    Scheme.AffineOpenCover.{0} (cmFieldRepresentative D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor γ₀ z K
      Y).actionObj.abelianScheme.X.left)
  [Finite U.I₀] (β : U.I₀ → U.I₀)
  (hβ : letI := auxiliaryStarRing D C
    ∀ i, coverOpens U i ≤ ι[(cmFieldRepresentative D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor γ₀ z K
      Y).actionObj.abelianScheme.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)
  {Q : letI := auxiliaryStarRing D C; Submodule κ (H1 (cmFieldRepresentative D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor γ₀ z K Y).actionObj.abelianScheme.X.hom U)}
  (hQ : letI := auxiliaryStarRing D C; IsCompl (hodgeF1 (cmFieldRepresentative D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor γ₀ z K Y).actionObj.abelianScheme.X.hom U) Q)
  [finiteHodge : letI := auxiliaryStarRing D C
    Module.Finite κ (hodgeF1 (cmFieldRepresentative D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor γ₀ z K
      Y).actionObj.abelianScheme.X.hom U)]

local notation "R[" k "]" => TrivSqZeroExt κ (Fin k → κ)
local notation "J[" k "]" => TrivSqZeroExt.kerIdeal κ (Fin k → κ)
local notation "b" k => Spec.map (fstMap κ k)
local notation "s" k => Spec.map (constMap κ k)
local notation "q" k => quotientBaseMap J[k]
local notation "res" k => coefficientResidueSchemeIso κ k
local notation "j" k => constantReductionIso (s k) (q k) (coefficientQuotient_comp_constant κ k) Bκ
local notation "Bₛ" k => (AbelianScheme.baseChange (s k)).obj Bκ
local notation "Uₛ" k => scalarAffineCover (Bκ).X.hom R[k] U
local notation "W₀" k => (((Yₜ).dualWitness P).pullback P (s k)).pullback P (q k)
local notation "hJ" k => kerIdeal_mul_self κ k

variable (k : ℕ)
  {dual : ArtinianPoincareDualFamily (R := TrivSqZeroExt κ (Fin k → κ))
    (Prerequisites.mk preservation square universality stability composition unitCoherence
      associativity comparison symmetry dualAbelianBaseChange polarizationStability)}
  (tens : ArtinianPoincareTensorFamily
    (Prerequisites.mk preservation square universality stability composition unitCoherence
      associativity comparison symmetry dualAbelianBaseChange polarizationStability) dual)
  (htens : tens.Perfect (TrivSqZeroExt.kerIdeal κ (Fin k → κ)))
  (hHodge : tens.HodgeCompatible (TrivSqZeroExt.kerIdeal κ (Fin k → κ)))
  (hSwap : tens.PolarizationSwap (TrivSqZeroExt.kerIdeal κ (Fin k → κ)) (kerIdeal_mul_self κ k))
  (hMark : tens.MarkingCompatible (TrivSqZeroExt.kerIdeal κ (Fin k → κ)) (kerIdeal_mul_self κ k))
  (hFun : tens.DualEndomorphismCompatible (TrivSqZeroExt.kerIdeal κ (Fin k → κ)) (kerIdeal_mul_self κ k))

local notation "cross" => constantPolarizedCross P Yₜ U β hβ hInv hQ k tens htens hHodge hSwap hMark dualityNaturality
local notation "Graphs" => (letI := starA; constantPolarizedGraphs P Yₜ U β hβ hInv hQ k tens htens
  hHodge hSwap hMark dualityNaturality)
local notation "ptDuals" => pointedPullbackDualData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality

/-- The projection of the split first-order test onto its residue field is
surjective on pointed finite étale monodromy. -/
theorem cmFirstOrderMonodromy_surjective :
    let t₀ := (FTest).obj.hom
    let s₀ := (OTest k).obj.hom
    Function.Surjective (fundamentalGroupMap (b k) t₀ s₀ (StructuredArrow.w (pt k).hom)
      (FTest).property.finiteFibers (OTest k).property.finiteFibers) := by
  exact specArtinianMonodromySurjectivity (fstMap κ k).hom (fstMap_surjective κ k) _ _ _

/-- The actual marked normalized lifts as the polarized Hodge steps of the
constant reference: the marked Hodge fibre equivalence for the split
first-order coefficient ring `κ[ε₁, …, εₖ]` over its residue field. -/
def cmMarkedFibreStepEquiv :=
  letI := starA
  letI : ∀ r : Index (fun _ => True), IsFinite (mu (Spec (.of κ)) r.val).X.hom :=
    (FTest).property.muFinite
  letI : ∀ r : Index (fun _ => True), Etale (mu (Spec (.of κ)) r.val).X.hom :=
    (FTest).property.muEtale
  letI : ∀ r : Index (fun _ => True), IsFinite (mu (Spec (.of R[k])) r.val).X.hom :=
    (OTest k).property.muFinite
  letI : ∀ r : Index (fun _ => True), Etale (mu (Spec (.of R[k])) r.val).X.hom :=
    (OTest k).property.muEtale
  letI : IsLocalRing (R[k] ⧸ RingHom.ker (fstMap κ k).hom) := coefficientQuotient_isLocalRing κ k
  markedCMHodgeEquiv D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
    (R := TrivSqZeroExt κ (Fin k → κ)) (κ := κ) (fstMap κ k).hom (fstMap_surjective κ k)
    (OTest k).obj.right.hom (FTest).obj.right.hom (Over.w (pt k).hom.right)
    (OTest k).obj.hom (FTest).obj.hom (StructuredArrow.w (pt k).hom) (OTest k).property.finiteFibers
    (FTest).property.finiteFibers (OTest k).property.lieNaturality (OTest k).property.torsionUnits
    (FTest).property.torsionUnits (ptDuals (pt k)) (OTest k).property.pairAdditivity
    (FTest).property.pairAdditivity K Y (B := Bₛ k) (hJ k)
    (maximalIdeal_mul_kerIdeal κ k) (res k) (coefficientResidueSchemeIso_comp κ k)
    (Uₛ k) (W₀ k) (j k) tens htens hHodge hSwap hMark
    (cmFirstOrderMonodromy_surjective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality γ₀ z k)

local notation "stepE" => cmMarkedFibreStepEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor γ₀ z K Y U k tens htens hHodge hSwap hMark

/-- The actual marked normalized lift as a polarized graph parameter. -/
def cmMarkedFibreGraphEquiv : (M k) ≃ Graphs :=
  letI := starA
  letI : ∀ r : Index (fun _ => True), IsFinite (mu (Spec (.of κ)) r.val).X.hom :=
    (FTest).property.muFinite
  letI : ∀ r : Index (fun _ => True), Etale (mu (Spec (.of κ)) r.val).X.hom :=
    (FTest).property.muEtale
  letI : ∀ r : Index (fun _ => True), IsFinite (mu (Spec (.of R[k])) r.val).X.hom :=
    (OTest k).property.muFinite
  letI : ∀ r : Index (fun _ => True), Etale (mu (Spec (.of R[k])) r.val).X.hom :=
    (OTest k).property.muEtale
  letI : IsLocalRing (R[k] ⧸ RingHom.ker (fstMap κ k).hom) := coefficientQuotient_isLocalRing κ k
  (markedCMHodgeEquiv D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
    (R := TrivSqZeroExt κ (Fin k → κ)) (κ := κ) (fstMap κ k).hom (fstMap_surjective κ k)
    (OTest k).obj.right.hom (FTest).obj.right.hom (Over.w (pt k).hom.right)
    (OTest k).obj.hom (FTest).obj.hom (StructuredArrow.w (pt k).hom) (OTest k).property.finiteFibers
    (FTest).property.finiteFibers (OTest k).property.lieNaturality (OTest k).property.torsionUnits
    (FTest).property.torsionUnits (ptDuals (pt k)) (OTest k).property.pairAdditivity
    (FTest).property.pairAdditivity K Y (B := Bₛ k) (hJ k)
    (maximalIdeal_mul_kerIdeal κ k) (res k) (coefficientResidueSchemeIso_comp κ k)
    (Uₛ k) (W₀ k) (j k) tens htens hHodge hSwap hMark
    (cmFirstOrderMonodromy_surjective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality γ₀ z k)).trans
  (constantPolarizedHodgeGraphEquiv P Yₜ U β hβ hInv hQ k tens htens hHodge hSwap hMark
    dualityNaturality hFun)

/-- The first-order residue mark compared to the constant reference on the
quotient presentation. -/
def cmFirstOrderHodgeMark (X : Marked (reduceG k) Y) :
    letI := starA
    Rationalization.of (quotientBaseChange J[k] X.1.obj.representative.1.actionObj.abelianScheme) ≅
      Rationalization.of (quotientBaseChange J[k] (Bₛ k)) :=
  letI := starA
  letI : ∀ r : Index (fun _ => True), IsFinite (mu (Spec (.of κ)) r.val).X.hom :=
    (FTest).property.muFinite
  letI : ∀ r : Index (fun _ => True), Etale (mu (Spec (.of κ)) r.val).X.hom :=
    (FTest).property.muEtale
  letI : ∀ r : Index (fun _ => True), IsFinite (mu (Spec (.of R[k])) r.val).X.hom :=
    (OTest k).property.muFinite
  letI : ∀ r : Index (fun _ => True), Etale (mu (Spec (.of R[k])) r.val).X.hom :=
    (OTest k).property.muEtale
  letI : IsLocalRing (R[k] ⧸ RingHom.ker (fstMap κ k).hom) := coefficientQuotient_isLocalRing κ k
  cmMarkedHodgeMark D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
    (R := TrivSqZeroExt κ (Fin k → κ)) (κ := κ) (fstMap κ k).hom
    (OTest k).obj.right.hom (FTest).obj.right.hom (Over.w (pt k).hom.right)
    (OTest k).obj.hom (FTest).obj.hom (StructuredArrow.w (pt k).hom) (OTest k).property.finiteFibers
    (FTest).property.finiteFibers (OTest k).property.lieNaturality (OTest k).property.torsionUnits
    (FTest).property.torsionUnits (ptDuals (pt k)) (OTest k).property.pairAdditivity
    (FTest).property.pairAdditivity K Y (B := Bₛ k) (res k)
    (coefficientResidueSchemeIso_comp κ k) (j k) X

local notation "hodgeMark" => cmFirstOrderHodgeMark D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor γ₀ z K Y k
local notation "graphEquiv" => cmMarkedFibreGraphEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor γ₀ z K Y U β hβ hInv hQ k tens htens hHodge hSwap hMark hFun

set_option maxHeartbeats 3000000 in
/-- The graph parameter of a marked class is the graph coordinate of its
polarized Hodge step. -/
theorem cmMarkedFibreGraphEquiv_val (x : M k) :
    (graphEquiv x).val = constantHodgeGraphEquiv Bκ U β hβ hInv hQ k (stepE x).val :=
  rfl

set_option maxHeartbeats 600000 in
/-- Every finite affine cover of a marked representative computes the
underlying Hodge step of its class. -/
theorem cmMarkedFibreStepEquiv_rep (X : Marked (reduceG k) Y)
    (Cₓ : letI := starA
      Scheme.AffineOpenCover.{0} X.1.obj.representative.1.actionObj.abelianScheme.X.left)
    [Finite Cₓ.I₀] :
    (stepE (Quotient.mk _ X : M k)).val.val =
      markedHodgeF1 (A := (letI := starA; X.1.obj.representative.1.actionObj.abelianScheme))
        (B := Bₛ k) (hJ k) Cₓ (Uₛ k) (hodgeMark X) := by
  letI := starA
  letI : ∀ r : Index (fun _ => True), IsFinite (mu (Spec (.of κ)) r.val).X.hom :=
    (FTest).property.muFinite
  letI : ∀ r : Index (fun _ => True), Etale (mu (Spec (.of κ)) r.val).X.hom :=
    (FTest).property.muEtale
  letI : ∀ r : Index (fun _ => True), IsFinite (mu (Spec (.of R[k])) r.val).X.hom :=
    (OTest k).property.muFinite
  letI : ∀ r : Index (fun _ => True), Etale (mu (Spec (.of R[k])) r.val).X.hom :=
    (OTest k).property.muEtale
  letI : IsLocalRing (R[k] ⧸ RingHom.ker (fstMap κ k).hom) := coefficientQuotient_isLocalRing κ k
  have r := (markedCMHodgeStep_rep D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
    (R := TrivSqZeroExt κ (Fin k → κ)) (κ := κ) (fstMap κ k).hom
      (OTest k).obj.right.hom (FTest).obj.right.hom (Over.w (pt k).hom.right)
    (OTest k).obj.hom (FTest).obj.hom (StructuredArrow.w (pt k).hom) (OTest k).property.finiteFibers
    (FTest).property.finiteFibers (OTest k).property.lieNaturality (OTest k).property.torsionUnits
    (FTest).property.torsionUnits (ptDuals (pt k)) (OTest k).property.pairAdditivity
    (FTest).property.pairAdditivity K Y (B := Bₛ k) (hJ k) (maximalIdeal_mul_kerIdeal κ k)
      (res k) (coefficientResidueSchemeIso_comp κ k)
      (Uₛ k) (W₀ k) (j k) tens htens hHodge hSwap hMark X Cₓ)
  exact r

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
