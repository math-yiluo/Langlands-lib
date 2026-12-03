import Langlands.CategoryTheory.RigidMarkedFibre
import Langlands.AbelianScheme.ConnectedGeometricPointHomFaithfulnessProof
import Langlands.Shimura.PEL.HarrisTaylorCMConnectedRigidity
import Langlands.Shimura.PEL.HarrisTaylorCMLevelGroupoid

/-! # Pullback and rigidity of pointed Harris level objects -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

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

section Pullback

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  {S T : Scheme.{0}} (b : T ⟶ S)

variable [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  {Ω : Type} [Field Ω] (t : Spec (.of Ω) ⟶ T)
  (ht : ∀ Y : Cover T, Finite (Fiber t Y))
  (hs : ∀ Y : Cover S, Finite (Fiber (t ≫ b) Y))
  (htor : TorsionFiniteEtaleStatement.{0})
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (huT : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(T, ⊤)))
  [hμfinS : ∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [hμetS : ∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [hμfinT : ∀ k : Index (fun _ => True), IsFinite (mu T k.val).X.hom]
  [hμetT : ∀ k : Index (fun _ => True), Etale (mu T k.val).X.hom]
  (dualData : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality b X)

local notation "pullData" => levelDataBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b compatibility h t ht hs htor huS huT dualData

variable (p : S ⟶ Spec (.of F))
  (lieNaturality : LieBaseChangeNaturalityStatement S)
  (addS : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S))
  (addT : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := T))

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "reflexS" => D.harrisTaylorReflexStructure C p

local notation "GS" => CMLevelGroupoid D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h htor p (t ≫ b) hs huS addS
local notation "GT" => CMLevelGroupoid D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h htor (b ≫ p) t ht huT addT
local notation "pullGood" => levelDataBaseChange_objectCondition D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability b compatibility h t ht hs htor huS huT dualData
  p lieNaturality
local notation "pullNum" => HarrisNumericalWeilLevel.levelDataBaseChange_numericalObjectCondition
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability b compatibility h t ht hs htor
  huS huT dualData lieNaturality L p

/-- Pullback of a normalized pointed object and its actual rational level witnesses. -/
def cmLevelGroupoidPullback (U : HarrisLevel D) : GS U ⥤ GT U := by
  letI := auxiliaryStarRing D C
  refine {
    obj := fun X => ⟨⟨pullData U X.obj.representative⟩,
      pullGood _ X.property.1, pullNum _ X.property.2⟩
    map := ?_
    map_id := ?_
    map_comp := ?_ }
  · intro X Y f
    refine ObjectProperty.homMk ⟨(RationalAlgebraAction.pullback b).mapIso f.hom.val, ?_⟩
    obtain ⟨q, he, hl⟩ := f.hom.property
    obtain ⟨hb, hlb⟩ := levelDataBaseChange_witness D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability b compatibility h t ht hs htor huS huT dualData addS addT
      X.obj.representative Y.obj.representative q f.hom.val he hl
    exact ⟨q, hb, hlb⟩
  · intro X
    apply ObjectProperty.hom_ext
    apply Subtype.ext
    exact (RationalAlgebraAction.pullback b).mapIso_refl _
  · intro X Y Z f g
    apply ObjectProperty.hom_ext
    apply Subtype.ext
    exact (RationalAlgebraAction.pullback b).mapIso_trans _ _

local notation "pullG" => cmLevelGroupoidPullback D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b compatibility h t ht hs htor huS huT dualData p lieNaturality addS addT
local notation "classesS" => cmLevelGroupoidClassEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
  p (t ≫ b) hs huS addS
local notation "classesT" => cmLevelGroupoidClassEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
  (b ≫ p) t ht huT addT
local notation "ClassesS" => HarrisNumericalWeilLevel.IsoClass D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality reflexS
  compatibility h (t ≫ b) hs htor huS addS L p
local notation "mkT" => cmLevelGroupoidClassOf D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
  (b ≫ p) t ht huT addT
local notation "pullClass" => classBaseChange D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b compatibility h t ht hs htor huS huT dualData p lieNaturality addS addT

/-- On pointed classes, the pullback functor induces the normalized class pullback. -/
theorem cmLevelGroupoidClassEquiv_pullback (U : HarrisLevel D)
    (q : Quotient (isIsomorphicSetoid (GS U))) :
    classesT U (isomorphismClasses.map (pullG U).toCatHom q) = pullClass U (classesS U q) := by
  induction q using Quotient.inductionOn with
  | _ X => rfl

open Langlands.CategoryTheory.RigidMarkedFibre in
/-- Pointed normalized lifts over the class of a rigid object admit a unique marking
up to marked isomorphism. -/
def cmLevelMarkedFibreEquiv {U : HarrisLevel D} (X : GT U) [Subsingleton (X ≅ X)] :
    MarkedClasses (pullG U) X ≃ {q : ClassesS U // pullClass U q = mkT X} := by
  refine (forgetEquiv (pullG U) X).trans (Equiv.subtypeEquiv (classesS U) ?_)
  intro q
  change isomorphismClasses.map (pullG U).toCatHom q = Quotient.mk _ X ↔
    pullClass U (classesS U q) = mkT X
  rw [← cmLevelGroupoidClassEquiv_pullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability b compatibility h t ht hs htor huS huT dualData p lieNaturality
    addS addT U q,
    ← cmLevelGroupoidClassEquiv_mk D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor
      (b ≫ p) t ht huT addT X]
  exact ⟨congrArg (classesT U), fun hq => (classesT U).injective hq⟩

end Pullback

section Rigidity

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})
  {Z : Scheme.{0}} [ConnectedSpace Z] [IsLocallyNoetherian Z] [QuasiSeparatedSpace Z]
  (p : Z ⟶ Spec (.of F)) (lieZ : LieBaseChangeNaturalityStatement Z)
  (hu : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(Z, ⊤)))
  [∀ k : Index (fun _ => True), IsFinite (mu Z k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu Z k.val).X.hom]
  (addZ : PositivePairAdditivity D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := Z))
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Z)
  (hs : ∀ Y : Cover Z, Finite (Fiber (𝟙 _ ≫ z) Y))

local notation "GZ" => CMLevelGroupoid D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h htor p (𝟙 _ ≫ z) hs hu addZ

include dualityNaturality polarizationStability lieZ in
/-- At sufficiently small level, every pointed normalized object over a connected
locally Noetherian base has trivial automorphisms. -/
theorem cmLevelGroupoid_aut_subsingleton (U : SmallCMLevel D) (X : GZ U.obj) :
    Subsingleton (X ≅ X) := by
  let := auxiliaryStarRing D C
  constructor
  intro e e'
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply Subtype.ext
  obtain ⟨q, he, hl⟩ := e.hom.hom.property
  obtain ⟨q', he', hl'⟩ := e'.hom.hom.property
  have hRigid : CMGeometricCoarseRigidity D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor U.obj :=
    cmSmallLevelRigidity D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h htor U.obj U.property
  exact witness_eq_of_geometricRigidity D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor connectedGeometricPointHomFaithfulness hRigid p lieZ hu addZ z hs
    X.obj.representative X.obj.representative X.property.1 X.property.2 q q'
    e.hom.hom.val e'.hom.hom.val he he' hl hl'

end Rigidity

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
