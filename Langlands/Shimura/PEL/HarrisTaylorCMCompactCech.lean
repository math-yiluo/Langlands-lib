import Langlands.Shimura.PEL.HarrisTaylorCMCompactDescent
import Langlands.Shimura.PEL.HarrisTaylorCMBaseAdmissibility
import Langlands.AbelianScheme.PolarizedFiniteLevel.DisjointAssembly
import Langlands.GroupScheme.Descent.CoproductTestDatum
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # Actual Čech data for compact Tate-normalized Harris CM matching families -/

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
local notation "dual" x:max => letI := auxiliaryStarRing D C
  PolarizedWeilLevel.PolarizedAction.dualWitness P (x).data.1
local notation "doubled" => CompactTateCMRepresentative.doubledPrimitivePolarization D C P compatibility h htor
local notation "identityComp" a:max =>
  (HarrisGeometricPoint.mk (HarrisGeometricPoint.Ω a) (𝟙 _)).comp (HarrisGeometricPoint.hom a)

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})

local notation "connectedClasses" => unpointedClassTowerPresheaf D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "overlap" => CompactTateCMDescentFamily.overlap D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "pullAt" => CompactTateCMRepresentative.pullbackAt D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "rigidity" U:max => CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h htor U

namespace CompactTateCMDescentFamily

open GroupScheme.Descent

/-- The underlying scheme of each connected piece of the cover. -/
abbrev chartScheme {K : Type} (W : K → Bases) (i : K) : Scheme.{0} := (W i).obj.left

/-- The coproduct morphism induced by the chart maps. It is étale when
each chart map is étale, and surjective when their images cover the base. -/
abbrev coverMap {S : Bases} {K : Type} {W : K → Bases} (g : ∀ i, W i ⟶ S) :
    (∐ chartScheme D C P W) ⟶ S.obj.left := Sigma.desc fun i => (g i).hom.left

instance coverLocallyNoetherian {K : Type} (W : K → Bases) : IsLocallyNoetherian (∐ chartScheme D C P W) :=
  (isLocallyNoetherian_iff_openCover (sigmaOpenCover (chartScheme D C P W))).mpr
    fun i => (W i).property.locallyNoetherian

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The covering morphism is étale if every chart map is étale. -/
theorem coverMap_etale {S : Bases} {K : Type} {W : K → Bases} (g : ∀ i, W i ⟶ S)
    (hg : ∀ i, Etale (g i).hom.left) : Etale (coverMap D C P g) :=
  IsZariskiLocalAtSource.sigmaDesc hg

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- A jointly surjective family gives a surjective morphism from the coproduct. -/
theorem coverMap_surjective {S : Bases} {K : Type} {W : K → Bases} (g : ∀ i, W i ⟶ S)
    (hg : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x) :
    Surjective (coverMap D C P g) := by
  apply Surjective.sigmaDesc_of_union_range_eq_univ
  exact Set.eq_univ_of_forall fun x => by
    obtain ⟨i, y, hxy⟩ := hg x
    exact Set.mem_iUnion.mpr ⟨i, y, hxy⟩

private instance cover_disjoint {K : Type} (X : K → Scheme.{0}) :
    IsIso (Sigma.desc (sigmaOpenCover X).f) := by
  change IsIso (Sigma.desc (Sigma.ι X))
  rw [Sigma.desc_ι]
  infer_instance

local notation "cover" W:max => sigmaOpenCover (chartScheme D C P W)
local notation "localAb" M:max => fun i => ab ((M).representative i)

/-- The abelian scheme on the coproduct assembled from the compact representatives. -/
def coverAbelian {K : Type} {W : K → Bases} {U : HarrisLevel D} {v : ∀ i, (tower (W i)).obj U}
    (M : DescentFamily W U v) : AbelianScheme (∐ chartScheme D C P W) :=
  DisjointAssembly.abelian (cover W) (localAb M)

local notation "coverAb" => coverAbelian D C P compatibility h htor

/-- The restriction of the assembled abelian scheme recovers each local representative. -/
def coverComponentIso {K : Type} {W : K → Bases} {U : HarrisLevel D} {v : ∀ i, (tower (W i)).obj U}
    (M : DescentFamily W U v) (i : K) :
    (AbelianScheme.baseChange (Sigma.ι (chartScheme D C P W) i)).obj (coverAb M) ≅ ab (M.representative i) :=
  DisjointAssembly.componentIso (cover W) (localAb M) i

/-- The actual dual of the assembled abelian scheme over the coproduct. -/
abbrev coverDual {K : Type} {W : K → Bases} {U : HarrisLevel D} {v : ∀ i, (tower (W i)).obj U}
    (M : DescentFamily W U v) : DualWitness (coverAb M) :=
  DisjointAssembly.dualWitness (cover W) (localAb M)

local notation "coverWitness" => coverDual D C P compatibility h htor

/-- The polarization on the coproduct whose restrictions are the doubled primitive maps. -/
def coverPolarization {K : Type} {W : K → Bases} {U : HarrisLevel D} {v : ∀ i, (tower (W i)).obj U}
    (M : DescentFamily W U v) : coverAb M ⟶ (coverWitness M).dual P :=
  DisjointAssembly.polarizationMap (cover W) (localAb M) P (fun i => dual (M.representative i))
    (fun i => doubled (M.representative i))

local notation "coverPol" => coverPolarization D C P compatibility h htor

/-- Each original chart recovers its doubled primitive polarization under the component isomorphism. -/
theorem coverPolarization_restrict {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (i : K) :
    (coverWitness M).pullbackMap P (Sigma.ι (chartScheme D C P W) i)
        ((coverWitness M).pullback P (Sigma.ι (chartScheme D C P W) i)) (coverPol M) =
      DualWitness.transportMap P (coverComponentIso D C P compatibility h htor M i)
        ((coverWitness M).pullback P (Sigma.ι (chartScheme D C P W) i)) (dual (M.representative i))
        (doubled (M.representative i)) :=
  DisjointAssembly.pullback_polarizationMap (cover W) (localAb M) P (fun j => dual (M.representative j))
    (fun j => doubled (M.representative j)) i

/-- The assembled map is an actual polarization. -/
theorem isPolarization_coverPolarization {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) :
    (coverWitness M).IsPolarization P (coverPol M) :=
  DisjointAssembly.isPolarization_polarizationMap (cover W) (localAb M) P
    (fun j => dual (M.representative j)) (fun j => doubled (M.representative j))
    (fun i => CompactTateCMRepresentative.isPolarization_doubledPrimitivePolarization D C P compatibility h htor
      (M.representative i))

/-- Regard a connected locally Noetherian scheme over `Spec F` as an admissible test. -/
def testBase {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T]
    (s : T ⟶ Spec (.of F)) : Bases := by
  let O : Over (Spec (.of F)) := Over.mk s
  let : IsLocallyNoetherian O.left := ‹IsLocallyNoetherian T›
  let : ConnectedSpace O.left := ‹ConnectedSpace T›
  exact ⟨O, (admissibleCMBase_iff_dualGeometry D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality O).mpr
    (fun B => ⟨relativeDualSchemeExistence.{0} _ B,
      relativeDualSchemeGeometry.{0} _ B (relativeDualSchemeExistence.{0} _ B)⟩)⟩

local notation "test" => testBase D C P

/-- Regard a map over `Spec F` from the test scheme as a map of admissible tests. -/
def testHom {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T]
    (s : T ⟶ Spec (.of F)) {Y : Bases} (a : T ⟶ Y.obj.left) (ha : a ≫ Y.obj.hom = s) : test s ⟶ Y :=
  ObjectProperty.homMk (Over.homMk a ha)

local notation "leg" => testHom D C P

omit [IsCMField F] [IsScalarTower ℚ F A] in
private theorem overF_eq {S : Bases} {K : Type} {W : K → Bases} (g : ∀ i, W i ⟶ S)
    {T : Scheme.{0}} {i j : K} (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (h : a ≫ (g i).hom.left = b ≫ (g j).hom.left) :
    a ≫ (W i).obj.hom = b ≫ (W j).obj.hom := by
  rw [← Over.w (g i).hom, ← Over.w (g j).hom, ← Category.assoc, ← Category.assoc, h]

local notation "overEq" => overF_eq D C P

omit [IsCMField F] [IsScalarTower ℚ F A] in
private theorem testSquare {S : Bases} {K : Type} {W : K → Bases} (g : ∀ i, W i ⟶ S)
    {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T] {i j : K}
    (s : T ⟶ Spec (.of F)) (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (ha : a ≫ (W i).obj.hom = s) (hb : b ≫ (W j).obj.hom = s)
    (hsq : a ≫ (g i).hom.left = b ≫ (g j).hom.left) : leg s a ha ≫ g i = leg s b hb ≫ g j := by
  apply ObjectProperty.hom_ext
  exact Over.OverMorphism.ext hsq

local notation "mkSquare" => testSquare D C P
local notation "testPoint" T:max => Classical.arbitrary (HarrisGeometricPoint T)

set_option maxHeartbeats 4800000 in
/-- The compact polarized level witness over a common connected test of the charts,
with the geometric point and the structure map over `Spec F` specified. -/
def chartWitnessAt {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T] {i j : K}
    (s : T ⟶ Spec (.of F)) (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (ha : a ≫ (W i).obj.hom = s) (hb : b ≫ (W j).obj.hom = s)
    (hsq : a ≫ (g i).hom.left = b ≫ (g j).hom.left) (z : HarrisGeometricPoint T) :
    CompactTateCMWitness D C P compatibility h htor (R := test s) (U := U)
      z (pullAt (leg s a ha) z (M.representative i))
      (pullAt (leg s b hb) z (M.representative j)) :=
  overlap M g hv (leg s a ha) (leg s b hb) (mkSquare g s a b ha hb hsq) z

set_option maxHeartbeats 4800000 in
/-- The group-scheme isomorphism of the compact witness on a common connected test,
with the structural map of the test supplied explicitly. -/
def chartIsoAt {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T] {i j : K}
    (s : T ⟶ Spec (.of F)) (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (ha : a ≫ (W i).obj.hom = s) (hb : b ≫ (W j).obj.hom = s)
    (hsq : a ≫ (g i).hom.left = b ≫ (g j).hom.left) :
    (GroupScheme.baseChange a).obj (ab (M.representative i)).toGrp ≅
      (GroupScheme.baseChange b).obj (ab (M.representative j)).toGrp :=
  grpIso (chartWitnessAt D C P compatibility h htor dualityNaturality polarizationStability
    M g hv s a b ha hb hsq (identityComp (testPoint T))).integralIso

local notation "isoAt" => chartIsoAt D C P compatibility h htor dualityNaturality polarizationStability

private theorem chartIsoAt_base_eq {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T] {i j : K}
    (s : T ⟶ Spec (.of F)) (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (ha : a ≫ (W i).obj.hom = s) (hb : b ≫ (W j).obj.hom = s)
    (hab : a ≫ (g i).hom.left = b ≫ (g j).hom.left) :
    isoAt M g hv s a b ha hb hab =
      isoAt M g hv (a ≫ (W i).obj.hom) a b rfl (overEq g a b hab).symm hab := by
  subst s
  rfl

local notation "isoAt_overF" => chartIsoAt_base_eq D C P compatibility h htor
  dualityNaturality polarizationStability

set_option maxHeartbeats 4800000 in
private theorem chartIsoAt_trans {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T] {i j l : K}
    (s : T ⟶ Spec (.of F)) (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left) (c : T ⟶ (W l).obj.left)
    (ha : a ≫ (W i).obj.hom = s) (hb : b ≫ (W j).obj.hom = s) (hc : c ≫ (W l).obj.hom = s)
    (hab : a ≫ (g i).hom.left = b ≫ (g j).hom.left)
    (hbc : b ≫ (g j).hom.left = c ≫ (g l).hom.left) :
    isoAt M g hv s a b ha hb hab ≪≫ isoAt M g hv s b c hb hc hbc =
      isoAt M g hv s a c ha hc (hab.trans hbc) := by
  have e := CompactTateCMDescentFamily.overlap_trans D C P compatibility h htor
    dualityNaturality polarizationStability M g hv G0 hRigid (leg s a ha) (leg s b hb) (leg s c hc)
    (mkSquare g s a b ha hb hab) (mkSquare g s b c hb hc hbc) (testPoint T)
  exact congrArg grpIso e

set_option maxHeartbeats 4800000 in
private theorem chartIsoAt_restrict {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    {T Z : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T]
    [IsLocallyNoetherian Z] [ConnectedSpace Z] {i j : K} (k : Z ⟶ T)
    (s : T ⟶ Spec (.of F)) (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (ha : a ≫ (W i).obj.hom = s) (hb : b ≫ (W j).obj.hom = s)
    (hab : a ≫ (g i).hom.left = b ≫ (g j).hom.left)
    (ha' : (k ≫ a) ≫ (W i).obj.hom = k ≫ s) (hb' : (k ≫ b) ≫ (W j).obj.hom = k ≫ s)
    (hab' : (k ≫ a) ≫ (g i).hom.left = (k ≫ b) ≫ (g j).hom.left) :
    GroupScheme.baseChangeCompIso a k (ab (M.representative i)).toGrp ≪≫
      ((GroupScheme.baseChange k).mapIso (isoAt M g hv s a b ha hb hab) ≪≫
        (GroupScheme.baseChangeCompIso b k (ab (M.representative j)).toGrp).symm) =
      isoAt M g hv (k ≫ s) (k ≫ a) (k ≫ b) ha' hb' hab' := by
  let r : test (k ≫ s) ⟶ test s := ObjectProperty.homMk (Over.homMk k rfl)
  let e := CompactTateCMDescentFamily.overlap_pullback D C P compatibility h htor
    dualityNaturality polarizationStability M g hv G0 hRigid (leg s a ha) (leg s b hb)
    (mkSquare g s a b ha hb hab) r (identityComp (testPoint T)) (testPoint Z)
    (mkSquare g (k ≫ s) (k ≫ a) (k ≫ b) ha' hb' hab')
  exact congrArg grpIso e

set_option maxHeartbeats 4800000 in
/-- The actual group isomorphisms of the matching family on all common connected tests. -/
def chartIsos {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U) :
    ConnectedChartIsos (fun i => (g i).hom.left) (fun i => (ab (M.representative i)).toGrp) where
  iso := by
    intro T _ _ i j a b hab
    exact isoAt M g hv (a ≫ (W i).obj.hom) a b rfl (overEq g a b hab).symm hab
  restrict := by
    intro T Z _ _ _ _ k i j a b hab
    let s := a ≫ (W i).obj.hom
    have hb : b ≫ (W j).obj.hom = s := (overEq g a b hab).symm
    have ha' : (k ≫ a) ≫ (W i).obj.hom = k ≫ s := Category.assoc _ _ _
    have hb' : (k ≫ b) ≫ (W j).obj.hom = k ≫ s :=
      (Category.assoc _ _ _).trans (congrArg (k ≫ ·) hb)
    have hab' : (k ≫ a) ≫ (g i).hom.left = (k ≫ b) ≫ (g j).hom.left := by
      simp only [Category.assoc, hab]
    exact (chartIsoAt_restrict D C P compatibility h htor dualityNaturality polarizationStability
      M g hv G0 hRigid k s a b rfl hb hab ha' hb' hab').trans
        (isoAt_overF M g hv (k ≫ s) (k ≫ a) (k ≫ b) ha' hb' hab')
  trans := by
    intro T _ _ i j l a b c hab hbc
    let s := a ≫ (W i).obj.hom
    have hb : b ≫ (W j).obj.hom = s := (overEq g a b hab).symm
    have hc : c ≫ (W l).obj.hom = s := (overEq g b c hbc).symm.trans hb
    change isoAt M g hv s a b rfl hb hab ≪≫
      isoAt M g hv (b ≫ (W j).obj.hom) b c rfl (overEq g b c hbc).symm hbc =
        isoAt M g hv s a c rfl hc (hab.trans hbc)
    rw [← isoAt_overF M g hv s b c hb hc hbc]
    exact chartIsoAt_trans D C P compatibility h htor dualityNaturality polarizationStability
      M g hv G0 hRigid s a b c rfl hb hc hab hbc

local notation "charts" => chartIsos D C P compatibility h htor dualityNaturality polarizationStability

/-- The connected-test comparisons of the assembled group on the covering coproduct. -/
def coverIsos {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U) :
    ConnectedTestIsos (coverMap D C P g) (coverAb M).toGrp :=
  (charts M g hv G0 hRigid).toConnectedTestIsos fun i =>
    grpIso (coverComponentIso D C P compatibility h htor M i)

/-- The actual group Čech datum for the assembled abelian scheme, using
the comparisons of the matching family and étaleness of each chart map. -/
def coverDatum {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left) : Datum (coverMap D C P g) (coverAb M).toGrp :=
  haveI := coverMap_etale D C P g het
  (coverIsos D C P compatibility h htor dualityNaturality polarizationStability M g hv G0 hRigid).datum

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
