import Langlands.Shimura.PEL.HarrisTaylorCMDivisionCriteria
import Langlands.AlgebraicGeometry.FiniteEtale.IdentityPoint

/-! # Harris CM classes at the identity of an algebraically closed field spectrum -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Scheme.Modules
open Langlands.GroupScheme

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

variable {Ω : Type} [Field Ω] (β : Spec (CommRingCat.of Ω) ⟶ Spec (.of F))

/-- The actual field test admits the whole connected Harris CM presheaf. -/
def cmConnectedFieldTest : AdmissibleCMBaseCategory D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality := by
  let : ConnectedSpace (Over.mk β).left :=
    inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of Ω)))
  let : IsLocallyNoetherian (Over.mk β).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of Ω)))
  refine ⟨Over.mk β, (admissibleCMBase_iff_dualGeometry D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality (Over.mk β)).mpr ?_⟩
  intro B
  exact ⟨relativeDualSchemeExistence.{0} _ B,
    relativeDualSchemeGeometry.{0} _ B (relativeDualSchemeExistence.{0} _ B)⟩

/-- The identity geometric point, with the original algebraically closed field. -/
def HarrisGeometricPoint.identity (Ω : Type) [Field Ω] [IsAlgClosed Ω] :
    HarrisGeometricPoint (Spec (CommRingCat.of Ω)) := ⟨Ω, 𝟙 _⟩

/-- The monodromy of the actual identity point fixes every adelic level orbit. -/
instance cmIdentityPoint_fundamentalGroup_subsingleton (Ω : Type) [Field Ω] [IsAlgClosed Ω] :
    Subsingleton (FundamentalGroup (HarrisGeometricPoint.identity Ω).hom
      (HarrisGeometricPoint.identity Ω).finiteFibers) :=
  fundamentalGroup_identity_subsingleton _

variable [IsAlgClosed Ω]
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

set_option hygiene false in
local notation "connected" => cmConnectedFieldTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality β

/-- The normalized rational-isogeny classes with Weil-compatible level at the
identity geometric point of the field test. -/
abbrev cmFieldIdentityClassTower : HarrisLevel D ⥤ Type 1 := by
  letI : ∀ k : Tate.Index (fun _ => True), IsFinite (mu (Spec (CommRingCat.of Ω)) k.val).X.hom :=
    (connected).property.muFinite
  letI : ∀ k : Tate.Index (fun _ => True), Etale (mu (Spec (CommRingCat.of Ω)) k.val).X.hom :=
    (connected).property.muEtale
  exact geometricClassTower D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality (connected).obj.hom compatibility h htor
    (connected).property.torsionUnits (connected).property.pairAdditivity
    (HarrisGeometricPoint.identity Ω)

/-- The componentwise presheaf on the actual field test recovers the pointed
class tower, naturally for all Harris transporter arrows. -/
def cmFieldTestClassTowerIso :
    disconnectedClassTower D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h htor
      (specTest D C preservation composition unitCoherence associativity comparison symmetry
        stability square universality Ω β) ≅
    cmFieldIdentityClassTower D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality β compatibility h htor := by
  let X := specTest D C preservation composition unitCoherence associativity comparison symmetry
    stability square universality Ω β
  let c : _root_.ConnectedComponents (Spec (CommRingCat.of Ω)) :=
    .mk (Classical.arbitrary _)
  exact disconnectedClassTowerConnectedIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor X (connected).property c ≪≫
    unpointedClassTowerEvaluationIso D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor
      connected (HarrisGeometricPoint.identity Ω)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
