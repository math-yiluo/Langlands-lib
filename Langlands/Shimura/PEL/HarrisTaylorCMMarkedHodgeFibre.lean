import Langlands.Shimura.PEL.HarrisTaylorCMMarkedLevelLifting
import Langlands.Shimura.PEL.PolarizedWeilMarkedReduction
import Langlands.Shimura.PEL.PolarizedWeilMarkedHodgeRealization
import Langlands.Shimura.PEL.HarrisTaylorCMArtinianNormalization
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPoincareTensorFamily
import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianRationalPolarizationCriterion
import Langlands.Shimura.PEL.PolarizedWeilMarkedHodgeStep

/-! # The classification of marked normalized lifts by their Hodge step -/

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

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.CategoryTheory.RigidMarkedFibre
open Langlands.Shimura.PEL.PolarizedWeilLevel

set_option quotPrecheck false
set_option maxHeartbeats 400000

variable {R κ : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  [Field κ] (φ : R →+* κ) (hφ : Function.Surjective φ)

local notation "Sᵣ" => Spec (CommRingCat.of R)
local notation "Sₖ" => Spec (CommRingCat.of κ)
local notation "b" => Spec.map (CommRingCat.ofHom φ)
local notation "prereqs" => Prerequisites.mk preservation square universality stability composition
  unitCoherence associativity comparison symmetry dualAbelianBaseChange polarizationStability
local notation "Pos" B => PositivePolarizedAction D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (S := B)

variable {Ω : Type} [Field Ω] (p : Spec (CommRingCat.of R) ⟶ Spec (.of F))
  (β : Spec (CommRingCat.of κ) ⟶ Spec (.of F)) (hp : Spec.map (CommRingCat.ofHom φ) ≫ p = β)
  (s : Spec (.of Ω) ⟶ Spec (CommRingCat.of R)) (t : Spec (.of Ω) ⟶ Spec (CommRingCat.of κ))
  (hsq : t ≫ Spec.map (CommRingCat.ofHom φ) = s)
  (hs : ∀ X : Cover (Spec (CommRingCat.of R)), Finite (Fiber s X))
  (ht : ∀ X : Cover (Spec (CommRingCat.of κ)), Finite (Fiber t X))
  (lieS : LieBaseChangeNaturalityStatement (Spec (CommRingCat.of R)))
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(Spec (CommRingCat.of R), ⊤)))
  (huT : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(Spec (CommRingCat.of κ), ⊤)))
  [∀ k : Index (fun _ => True), IsFinite (mu (Spec (CommRingCat.of R)) k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu (Spec (CommRingCat.of R)) k.val).X.hom]
  [∀ k : Index (fun _ => True), IsFinite (mu (Spec (CommRingCat.of κ)) k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu (Spec (CommRingCat.of κ)) k.val).X.hom]
  (dualData : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := Spec (CommRingCat.of R)),
    PositivePullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality (Spec.map (CommRingCat.ofHom φ)) X)
  (addS : PositivePairAdditivity D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality (S := Spec (CommRingCat.of R)))
  (addT : PositivePairAdditivity D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality (S := Spec (CommRingCat.of κ)))
  (U : HarrisLevel D)

local notation "G" => CMLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "GS" => G p s hs huS addS U
local notation "GT" => G β t ht huT addT U
local notation "reduceG" => cmLevelGroupoidPullbackAlong D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor b p β s t hp hsq hs ht lieS huS huT dualData addS addT U
local notation "under" => cmLevelUnderlyingMark D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor b p β s t hp hsq hs ht lieS huS huT dualData addS addT
local notation "cAction" => cmLevelPullbackAlongActionIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor b p β s t hp hsq hs ht lieS huS huT dualData addS addT
local notation "W↓" X => cmMarkedLevelReductionDual D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality b dualData X
local notation "Multiple" => CMMarkedLevelMultiple D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality b dualData

variable (Y : CMLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor β t ht huT addT U)

local notation "Yₜ" => (letI := auxiliaryStarRing D C; Y.obj.representative.1)
local notation "MarkedY" => Marked reduceG Y
local notation "MClasses" => MarkedClasses reduceG Y
local notation "J" => RingHom.ker φ
local notation "cMap" => quotientBaseMap J
/- The quotient ring written with the instance path of `Ideal.Quotient.mk`, so that
its spectrum is syntactically the source of `quotientBaseMap`. -/
local notation "Rq[" R "," I "]" => @HasQuotient.Quotient R (@Ideal R (@Ring.toSemiring R CommRing.toRing))
  (@Ideal.instHasQuotient R CommRing.toRing) I
local notation "S₀" => Spec (CommRingCat.of Rq[R, J])

variable [IsLocalRing (R ⧸ RingHom.ker φ)]
  (hI : RingHom.ker φ * RingHom.ker φ = ⊥) (hm : IsLocalRing.maximalIdeal R * RingHom.ker φ = ⊥)
  (i : Spec (CommRingCat.of Rq[R, RingHom.ker φ]) ≅ Spec (CommRingCat.of κ))
  (hq : i.hom ≫ Spec.map (CommRingCat.ofHom φ) = quotientBaseMap (RingHom.ker φ))
  {B : AbelianScheme (Spec (CommRingCat.of R))}
  (V : Scheme.AffineOpenCover.{0} B.X.left) [Finite V.I₀]
  (W : DualWitness (quotientBaseChange (RingHom.ker φ) B))
  (j : letI := auxiliaryStarRing D C
    quotientBaseChange (RingHom.ker φ) B ≅
      (AbelianScheme.baseChange i.hom).obj Y.obj.representative.1.actionObj.abelianScheme)

local notation "YQ" => (letI := auxiliaryStarRing D C; polarizedPullbackSurjective prereqs i.hom Yₜ)
local notation "Z" => (letI := auxiliaryStarRing D C
  transportDvrGenericPolarizedAction prereqs YQ (quotientBaseChange J B) W j)
local notation "mEquiv[" X "]" => polarizedReferenceMarkEquiv prereqs b i hq Yₜ j X

/-- The actual abelian scheme and its chosen finite affine cover for a
marked level representative. -/
abbrev cmMarkedHodgeCover (X : GS) :
    letI := auxiliaryStarRing D C
    FiniteDeRhamAffineCover X.obj.representative.1.actionObj.abelianScheme.X.left :=
  letI := auxiliaryStarRing D C
  @finiteAffineCover _ (QuasiCompact.compactSpace_of_compactSpace X.obj.representative.1.actionObj.abelianScheme.X.hom)

local notation "cov" X => cmMarkedHodgeCover D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality compatibility h htor p s hs huS addS U X

/-- The rational marking in the quotient presentation with the chosen reference. -/
def cmMarkedHodgeMark (X : MarkedY) :
    letI := auxiliaryStarRing D C
    Rationalization.of (quotientBaseChange J X.1.obj.representative.1.actionObj.abelianScheme) ≅
      Rationalization.of (quotientBaseChange J B) :=
  letI := auxiliaryStarRing D C
  mEquiv[X.1.obj.representative.1] (RationalAlgebraAction.underlyingIso (under X.2))

local notation "mark" => cmMarkedHodgeMark D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor φ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y i hq j

variable {dual : ArtinianPoincareDualFamily (R := R)
    (Prerequisites.mk preservation square universality stability composition unitCoherence
      associativity comparison symmetry dualAbelianBaseChange polarizationStability)}
  (tens : ArtinianPoincareTensorFamily
    (Prerequisites.mk preservation square universality stability composition unitCoherence
      associativity comparison symmetry dualAbelianBaseChange polarizationStability) dual)
  (htens : tens.Perfect (RingHom.ker φ)) (hHodge : tens.HodgeCompatible (RingHom.ker φ))
  (hSwap : tens.PolarizationSwap (RingHom.ker φ) hI) (hMark : tens.MarkingCompatible (RingHom.ker φ) hI)

local notation "pairing" => (letI := auxiliaryStarRing D C
  (tens.polarizationPairing hI htens V W (Z).polarization (Z).isPolarization).toLinearMap)
local notation "Steps" => (letI := auxiliaryStarRing D C
  PolarizedHodgeSteps (P := prereqs) hI V YQ W j pairing)

include hm hq hHodge hSwap hMark in
/-- The Hodge step of a marked representative. -/
private def polarizedStepOfMarked (X : MarkedY) : Steps :=
  letI := auxiliaryStarRing D C
  haveI := (cov X.1).finite
  polarizedHodgeStepOfResidueMark prereqs hI hm b i hq Yₜ V W j tens htens hHodge hSwap hMark
    dualityNaturality X.1.obj.representative.1 (cov X.1).cover (W↓ X.1.obj.representative.1)
    (RationalAlgebraAction.underlyingIso (under X.2))
    (cmLevelUnderlyingMark_multiple D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor b p β s t hp hsq hs ht lieS huS huT dualData addS addT X.2)
    (fun a => RationalAlgebraAction.intertwines (under X.2).hom a)

local notation "stepMarked" => polarizedStepOfMarked D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor φ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y hI hm i hq V W j
  tens htens hHodge hSwap hMark

include hm hq hHodge hSwap hMark in
private theorem polarizedStepOfMarked_val (X : MarkedY) :
    letI := auxiliaryStarRing D C
    haveI := (cov X.1).finite
    (stepMarked X).1.1 = markedHodgeF1 hI (cov X.1).cover V (mark X) :=
  rfl

private theorem underlyingIso_pullback_trans {S S' : Scheme.{0}} {Dₐ : Type} [Ring Dₐ] [Algebra ℚ Dₐ]
    (c : S' ⟶ S) {M N : RationalAlgebraAction S Dₐ} {K : RationalAlgebraAction S' Dₐ} (f : M ≅ N)
    (e : (RationalAlgebraAction.pullback c).obj N ≅ K) :
    RationalAlgebraAction.underlyingIso ((RationalAlgebraAction.pullback c).mapIso f ≪≫ e) =
      rationalBaseChangeIso c (RationalAlgebraAction.underlyingIso f) ≪≫
        RationalAlgebraAction.underlyingIso e :=
  Iso.ext rfl

private theorem rationalBaseChangeIso_refl {S S' : Scheme.{0}} (c : S' ⟶ S) (M : AbelianScheme S) :
    rationalBaseChangeIso c (Iso.refl (Rationalization.of M)) = Iso.refl _ :=
  (rationalBaseChange c).mapIso_refl _

private theorem markedHodgeMark_comp {X X' : MarkedY} (g : X.1 ≅ X'.1)
    (hg : (reduceG).mapIso g ≪≫ X'.2 = X.2) :
    letI := auxiliaryStarRing D C
    rationalBaseChangeIso cMap (RationalAlgebraAction.underlyingIso g.hom.hom.val) ≪≫ mark X' = mark X := by
  letI := auxiliaryStarRing D C
  apply (polarizedReferenceMarkEquiv_comp_iff prereqs b i hq Yₜ j X.1.obj.representative.1
    X'.1.obj.representative.1 _ _ _).mpr
  have hc := (cmLevelUnderlyingMark_comp D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor b p β s t hp hsq hs ht lieS huS huT dualData addS addT g X'.2).symm
  rw [hg] at hc
  rw [← underlyingIso_pullback_trans, hc]

include hm hq hHodge hSwap hMark in
private theorem polarizedStepOfMarked_respects (X X' : MarkedY)
    (hXX : ∃ g : X.1 ≅ X'.1, (reduceG).mapIso g ≪≫ X'.2 = X.2) : stepMarked X = stepMarked X' := by
  letI := auxiliaryStarRing D C
  obtain ⟨g, hg⟩ := hXX
  let := (cov X.1).finite
  let := (cov X'.1).finite
  apply Subtype.ext
  apply Subtype.ext
  rw [polarizedStepOfMarked_val D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
    φ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y hI hm i hq V W j tens htens hHodge
    hSwap hMark X,
    polarizedStepOfMarked_val D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
    φ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y hI hm i hq V W j tens htens hHodge
    hSwap hMark X']
  apply (markedHodgeF1_eq_iff hI (cov X.1).cover (cov X'.1).cover V (mark X) (mark X')).mpr
  refine ⟨RationalAlgebraAction.underlyingIso g.hom.hom.val, ?_⟩
  have he := markedHodgeMark_comp D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor φ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y i hq j g hg
  rw [← he, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

include hm hq hHodge hSwap hMark in
/-- A marked class determines a complemented invariant self-annihilating
Hodge step on the chosen reference. -/
def markedCMHodgeStep : MClasses → Steps :=
  Quotient.lift stepMarked (polarizedStepOfMarked_respects D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor φ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y hI hm i hq V W j
    tens htens hHodge hSwap hMark)

local notation "step" => markedCMHodgeStep D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor φ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y hI hm i hq V W j
  tens htens hHodge hSwap hMark

include hm hq hHodge hSwap hMark in
private theorem markedCMHodgeStep_mk (X : MarkedY) : step (Quotient.mk _ X) = stepMarked X :=
  rfl

include hm hq hHodge hSwap hMark in
/-- A representative and any finite affine cover compute the same marked step. -/
theorem markedCMHodgeStep_rep (X : MarkedY)
    (Cₓ : letI := auxiliaryStarRing D C
      Scheme.AffineOpenCover.{0} X.1.obj.representative.1.actionObj.abelianScheme.X.left)
    [Finite Cₓ.I₀] : (step (Quotient.mk _ X)).val.val = markedHodgeF1 hI Cₓ V (mark X) := by
  let := (cov X.1).finite
  rw [markedCMHodgeStep_mk D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
    φ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y hI hm i hq V W j tens htens hHodge
    hSwap hMark X,
    polarizedStepOfMarked_val D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
    φ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y hI hm i hq V W j tens htens hHodge
    hSwap hMark X]
  apply (markedHodgeF1_eq_iff hI (cov X.1).cover Cₓ V (mark X) (mark X)).mpr
  exact ⟨Iso.refl _, by rw [rationalBaseChangeIso_refl, Iso.self_symm_id]⟩

local notation "rep" => markedCMHodgeStep_rep D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality dualityNaturality polarizationStability compatibility
  h htor φ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y hI hm i hq V W j
  tens htens hHodge hSwap hMark

include hφ hm hq hHodge hSwap hMark in
private theorem markedCMHodgeStep_injective : Function.Injective step := by
  letI := auxiliaryStarRing D C
  let : Surjective b := specMap_surjective_of_squareZero_ker φ hφ hI
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro X X' hXX
  let Cₓ := cov X.1
  let Cₓ' := cov X'.1
  let := Cₓ.finite
  let := Cₓ'.finite
  have he : (step (Quotient.mk _ X)).val.val = (step (Quotient.mk _ X')).val.val :=
    congrArg (fun L : Steps => L.val.val) hXX
  rw [rep X Cₓ.cover, rep X' Cₓ'.cover] at he
  obtain ⟨g, hg⟩ := (markedHodgeF1_eq_iff hI Cₓ.cover Cₓ'.cover V (mark X) (mark X')).mp he
  have hg' : rationalBaseChangeIso cMap g ≪≫ mark X' = mark X := by
    rw [hg, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have hb := (polarizedReferenceMarkEquiv_comp_iff prereqs b i hq Yₜ j X.1.obj.representative.1
    X'.1.obj.representative.1 _ _ g).mp hg'
  let e := X.2 ≪≫ X'.2.symm
  have hc := cmLevelUnderlyingMark_comp_symm D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor b p β s t hp hsq hs ht lieS huS huT dualData addS addT X.2 X'.2
  have hb' : rationalBaseChangeIso b g =
      RationalAlgebraAction.underlyingIso (cAction X.1 ≪≫ e.hom.hom.val ≪≫ (cAction X'.1).symm) := by
    rw [hc, ← hb, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  obtain ⟨d, hd⟩ := cmLevelPullbackAlong_liftIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor b p β s t hp hsq hs ht lieS huS huT dualData addS addT e g hb'
  refine Quotient.sound ⟨d, ?_⟩
  rw [hd, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

include hφ hm hq hHodge hSwap hMark in
/-- Every invariant self-annihilating complemented Hodge step comes from a
marked normalized lift. -/
private theorem markedCMHodgeStep_surjective
    (hα : Function.Surjective (fundamentalGroupMap b t s hsq ht hs)) : Function.Surjective step := by
  intro L₁
  let := auxiliaryStarRing D C
  obtain ⟨X, Cₓ, hCₓ, g, hStep, hAct, hmul⟩ := exists_residueMark_of_polarizedHodgeStep prereqs hI hm
    b i hq Yₜ V W j tens htens hHodge hSwap hMark dualityNaturality L₁ (fun X => W↓ X)
  let := hCₓ
  let iX : (RationalAlgebraAction.pullback b).obj X.actionObj ≅ (Yₜ).actionObj :=
    RationalAlgebraAction.isoMk g hAct
  have hmul' : Multiple X Yₜ iX 1 := hmul
  have hY : D.HarrisTaylorCMDeterminantDimensionCondition C β (Yₜ).actionObj.abelianScheme
      (Yₜ).actionObj.action :=
    (determinantDimensionCondition_iff D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality β Yₜ).mpr Y.property
  have hYb : D.HarrisTaylorCMDeterminantDimensionCondition C (b ≫ p) (Yₜ).actionObj.abelianScheme
      (Yₜ).actionObj.action := by
    rw [hp]; exact hY
  have hX : D.HarrisTaylorCMDeterminantDimensionCondition C p X.actionObj.abelianScheme
      X.actionObj.action :=
    D.harrisTaylorCMArtinianNormalization C R κ φ hφ p X.actionObj (Yₜ).actionObj ⟨iX⟩ hYb
  have hX' := (determinantDimensionCondition_iff D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality p X).mp hX
  obtain ⟨v, e, he⟩ := exists_cmMarkedLiftLevel D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor b p β s t hp hsq hs ht lieS huS huT dualData addS addT X hX' Y iX 1 hmul' hα
  let M : MarkedY := ⟨_, e⟩
  have heq : mark M = mEquiv[X] g := by
    change mEquiv[X] (RationalAlgebraAction.underlyingIso (under e)) = _
    rw [he, show RationalAlgebraAction.underlyingIso iX = g from Iso.ext rfl]
  have hStep' : markedHodgeF1 hI Cₓ V (mEquiv[X] g) = L₁.val.val := hStep
  have hrep : (step (Quotient.mk _ M)).val.val = markedHodgeF1 hI Cₓ V (mark M) := rep M Cₓ
  exact ⟨Quotient.mk _ M, Subtype.ext (Subtype.ext
    (hrep.trans ((congrArg (markedHodgeF1 hI Cₓ V) heq).trans hStep')))⟩

include hφ hm hq hHodge hSwap hMark in
/-- The marked normalized fibre is equivalent to the invariant
self-annihilating complemented lifts of the Hodge step. -/
def markedCMHodgeEquiv
    (hα : Function.Surjective (fundamentalGroupMap b t s hsq ht hs)) : MClasses ≃ Steps :=
  Equiv.ofBijective step ⟨markedCMHodgeStep_injective D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor φ hφ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y hI hm i hq V W j
    tens htens hHodge hSwap hMark,
    markedCMHodgeStep_surjective D C preservation composition unitCoherence associativity comparison symmetry
      stability square universality dualityNaturality polarizationStability compatibility h htor
      φ hφ p β hp s t hsq hs ht lieS huS huT dualData addS addT U Y hI hm i hq V W j
      tens htens hHodge hSwap hMark hα⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
