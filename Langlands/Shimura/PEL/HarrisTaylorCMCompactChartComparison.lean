import Langlands.Shimura.PEL.HarrisTaylorCMCompactEffectivity
import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentStatement
import Langlands.GroupScheme.Descent.ChartComparison

/-! # Comparison of the descended Harris CM scheme on common tests -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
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
  (P : Prerequisites.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "Bases" => AdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "tower" => unpointedClassTower D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility h htor
local notation "DescentFamily" => CompactTateCMDescentFamily D C P compatibility h htor
local notation "ab" x:max => letI := auxiliaryStarRing D C; (x).data.1.actionObj.abelianScheme
local notation "identityComp" a:max =>
  (HarrisGeometricPoint.mk (HarrisGeometricPoint.Ω a) (𝟙 _)).comp (HarrisGeometricPoint.hom a)

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})

local notation "connectedClasses" => unpointedClassTowerPresheaf D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "rigidity" U:max => CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h htor U

namespace CompactTateCMDescentFamily

open GroupScheme.Descent

local notation "pullAt" => CompactTateCMRepresentative.pullbackAt D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "coverAb" => coverAbelian D C P compatibility h htor
local notation "componentIso" => coverComponentIso D C P compatibility h htor
local notation "coverIsos'" => coverIsos D C P compatibility h htor dualityNaturality polarizationStability
local notation "charts" => chartIsos D C P compatibility h htor dualityNaturality polarizationStability
local notation "datum" => coverDatum D C P compatibility h htor dualityNaturality polarizationStability

local notation "PolarizedDescent" => PolarizedCoverDescent D C P compatibility h htor
local notation "test" => testBase D C P
local notation "leg" => testHom D C P
local notation "atChart" => PolarizedCoverDescent.comparisonAtChart D C P compatibility h htor

private theorem grpIso_eqToIso {T : Scheme.{0}} {X Y : AbelianScheme T} (hXY : X = Y) :
    grpIso (eqToIso hXY) = eqToIso (congrArg (fun A : AbelianScheme T => A.toGrp) hXY) := by
  subst Y
  rfl

set_option maxHeartbeats 3200000 in
private theorem grpIso_baseChangeSquareIso {S V W T : Scheme.{0}} (f : V ⟶ S) (g : W ⟶ S)
    (a : T ⟶ V) (b : T ⟶ W) (hsq : a ≫ f = b ≫ g) (B : AbelianScheme S) :
    grpIso (AbelianScheme.baseChangeSquareIso f g a b hsq B) = squareComparison f a g b hsq B.toGrp := by
  let hA := congrArg (fun r => (AbelianScheme.baseChange r).obj B) hsq
  let hG := congrArg (fun r => (GroupScheme.baseChange r).obj B.toGrp) hsq
  let c := (GroupScheme.baseChangeCompIso f a B.toGrp).symm
  let d := GroupScheme.baseChangeCompIso g b B.toGrp
  have he : grpIso (eqToIso hA) = eqToIso hG := grpIso_eqToIso hA
  calc
    grpIso (AbelianScheme.baseChangeSquareIso f g a b hsq B) =
        c ≪≫ grpIso (eqToIso hA) ≪≫ d := by
      apply Iso.ext
      rfl
    _ = c ≪≫ eqToIso hG ≪≫ d := congrArg (fun k => c ≪≫ k ≪≫ d) he
    _ = squareComparison f a g b hsq B.toGrp := by
      simp only [c, d, squareComparison, GroupScheme.Descent.pullbackComparison,
        eqToIso_refl, Iso.trans_refl, Iso.symm_symm_eq, Iso.trans_assoc]

set_option maxHeartbeats 4800000 in
/-- The original chart witness, transported to a prescribed geometric point of
the common test. Its actual isomorphism is the one used in the Čech datum. -/
def transitionWitness {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T] {i j : K}
    (s : T ⟶ Spec (.of F)) (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (ha : a ≫ (W i).obj.hom = s) (hb : b ≫ (W j).obj.hom = s)
    (hsq : a ≫ (g i).hom.left = b ≫ (g j).hom.left) (z : HarrisGeometricPoint T) :
    CompactTateCMWitness D C P compatibility h htor (R := test s) (U := U)
      z (pullAt (leg s a ha) z (M.representative i)) (pullAt (leg s b hb) z (M.representative j)) :=
  let w := identityComp (Classical.arbitrary (HarrisGeometricPoint T))
  CompactTateCMWitness.atPoint D C P compatibility h htor dualityNaturality polarizationStability
    (leg s a ha) (leg s b hb) w z (M.representative i) (M.representative j)
    (chartWitnessAt D C P compatibility h htor dualityNaturality polarizationStability
      M g hv s a b ha hb hsq w)

local notation "transWitness" => transitionWitness D C P compatibility h htor
  dualityNaturality polarizationStability

set_option maxHeartbeats 9600000 in
/-- The original chart transition intertwines the two comparisons with the
canonical base-change square of the global family. -/
theorem PolarizedCoverDescent.comparisonAtChart_square
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het))
    {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T] {i j : K}
    (s : T ⟶ Spec (.of F)) (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (ha : a ≫ (W i).obj.hom = s) (hb : b ≫ (W j).obj.hom = s)
    (hsq : a ≫ (g i).hom.left = b ≫ (g j).hom.left) (z : HarrisGeometricPoint T) :
    (AbelianScheme.baseChange a).mapIso (atChart R i) ≪≫
        (transWitness M g hv s a b ha hb hsq z).integralIso =
      AbelianScheme.baseChangeSquareIso (g i).hom.left (g j).hom.left a b hsq R.abelian ≪≫
        (AbelianScheme.baseChange b).mapIso (atChart R j) := by
  subst s
  let I := chartScheme D C P W
  let p := coverMap D C P g
  have : Etale p := coverMap_etale D C P g het
  let d := datum M g hv G0 hRigid het
  let u := Sigma.ι I i
  let w := Sigma.ι I j
  let a' := a ≫ u
  let b' := b ≫ w
  have hu : u ≫ p = (g i).hom.left := Sigma.ι_comp_desc (fun k : K => (g k).hom.left) i
  have hw : w ≫ p = (g j).hom.left := Sigma.ι_comp_desc (fun k : K => (g k).hom.left) j
  have h₁ : a' ≫ p = a ≫ (g i).hom.left := (Category.assoc _ _ _).trans (congrArg (a ≫ ·) hu)
  have h₂ : b' ≫ p = b ≫ (g j).hom.left := (Category.assoc _ _ _).trans (congrArg (b ≫ ·) hw)
  have h' : a' ≫ p = b' ≫ p := h₁.trans (hsq.trans h₂.symm)
  let F := coverIsos' M g hv G0 hRigid
  let q := pullback.lift a' b' h'
  let A₁ : CoproductFactor I a' := ⟨i, a, rfl⟩
  let A₂ : CoproductFactor I b' := ⟨j, b, rfl⟩
  let e₁ := grpIso (componentIso M i)
  let e₂ := grpIso (componentIso M j)
  let t := grpIso (transWitness M g hv (a ≫ (W i).obj.hom) a b rfl hb hsq z).integralIso
  have e : d.transition a' b' h' = chartPullbackIso (rfl : a ≫ u = a') e₁ ≪≫
      t ≪≫ (chartPullbackIso (rfl : b ≫ w = b') e₂).symm := by
    have ht : pullIso q (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) d.overlap =
        F.iso T a' b' h' := F.overlap_onTest q (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) h'
    have he := (charts M g hv G0 hRigid).toConnectedTestIsos_iso
      (fun k => grpIso (componentIso M k)) A₁ A₂ h'
    exact ht.trans he
  have he := descendedChartIso_overlap (grpIso R.comparison) R.compatible hu hw e₁ e₂ a b hsq h' t e
  have hcan := grpIso_baseChangeSquareIso (g i).hom.left (g j).hom.left a b hsq R.abelian
  rw [← hcan] at he
  exact congrArg (ofGrpIso (A := (AbelianScheme.baseChange a).obj
      ((AbelianScheme.baseChange (g i).hom.left).obj R.abelian))
    (B := (AbelianScheme.baseChange b).obj (ab (M.representative j)))) he

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
