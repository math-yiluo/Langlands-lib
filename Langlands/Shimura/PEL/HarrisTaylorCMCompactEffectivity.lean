import Langlands.Shimura.PEL.HarrisTaylorCMCompactCech
import Langlands.AbelianScheme.PolarizedFiniteLevel.CechComparisons

/-! # Polarized effectivity for the Harris CM Čech datum -/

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
local notation "rigidity" U:max => CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h htor U

namespace CompactTateCMDescentFamily

open GroupScheme.Descent

local notation "Rep" => CompactTateCMRepresentative D C P compatibility h htor
local notation "Witness" => CompactTateCMWitness D C P compatibility h htor
local notation "pullAt" => CompactTateCMRepresentative.pullbackAt D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "coverAb" => coverAbelian D C P compatibility h htor
local notation "coverW" => coverDual D C P compatibility h htor
local notation "coverPol" => coverPolarization D C P compatibility h htor
local notation "componentIso" => coverComponentIso D C P compatibility h htor
local notation "coverIsos'" => coverIsos D C P compatibility h htor dualityNaturality polarizationStability
local notation "charts" => chartIsos D C P compatibility h htor dualityNaturality polarizationStability
local notation "datum" => coverDatum D C P compatibility h htor dualityNaturality polarizationStability

set_option maxHeartbeats 4800000 in
private theorem witness_preserves_with_pulledback_duals {R S T : Bases} {U : HarrisLevel D}
    {a : HarrisGeometricPoint S.obj.left} {b : HarrisGeometricPoint T.obj.left}
    (f : R ⟶ S) (g : R ⟶ T) (z : HarrisGeometricPoint R.obj.left)
    (x : Rep S a U) (y : Rep T b U) (e : Witness z (pullAt f z x) (pullAt g z y)) :
    let X := (dual x).pullback P f.hom.left
    let Y := (dual y).pullback P g.hom.left
    DualWitness.transportMap P e.integralIso X Y ((dual y).pullbackMap P g.hom.left Y (doubled y)) =
      (dual x).pullbackMap P f.hom.left X (doubled x) := by
  dsimp only
  let X := (dual x).pullback P f.hom.left
  let Y := (dual y).pullback P g.hom.left
  let X' := dual (pullAt f z x)
  let Y' := dual (pullAt g z y)
  let lam := (dual x).pullbackMap P f.hom.left X (doubled x)
  let mu := (dual y).pullbackMap P g.hom.left Y (doubled y)
  let lam' := (dual x).pullbackMap P f.hom.left X' (doubled x)
  let mu' := (dual y).pullbackMap P g.hom.left Y' (doubled y)
  let Xab := (AbelianScheme.baseChange f.hom.left).obj (ab x)
  let Yab := (AbelianScheme.baseChange g.hom.left).obj (ab y)
  let i : Xab ≅ Yab := e.integralIso
  have hx : DualWitness.transportMap P (Iso.refl _) X X' lam' = lam :=
    (dual x).pullbackMap_transport_refl P f.hom.left X X' (doubled x)
  have hy : DualWitness.transportMap P (Iso.refl _) Y Y' mu' = mu :=
    (dual y).pullbackMap_transport_refl P g.hom.left Y Y' (doubled y)
  have hp : DualWitness.transportMap P i X' Y' mu' = lam' :=
    CompactTateCMWitness.preserves_doubledPrimitivePolarization D C P compatibility h htor
      dualityNaturality polarizationStability f g z x y e
  change DualWitness.transportMap P i X Y mu = lam
  calc
    DualWitness.transportMap P i X Y mu =
        DualWitness.transportMap P i X Y (DualWitness.transportMap P (Iso.refl Yab) Y Y' mu') :=
      congrArg (DualWitness.transportMap P i X Y) hy.symm
    _ = DualWitness.transportMap P (i ≪≫ Iso.refl Yab) X Y' mu' :=
      (DualWitness.transportMap_trans P i (Iso.refl Yab) X Y Y' mu').symm
    _ = DualWitness.transportMap P i X Y' mu' :=
      congrArg (fun j : Xab ≅ Yab => DualWitness.transportMap P j X Y' mu') (Iso.trans_refl i)
    _ = DualWitness.transportMap P (Iso.refl Xab ≪≫ i) X Y' mu' :=
      congrArg (fun j : Xab ≅ Yab => DualWitness.transportMap P j X Y' mu') (Iso.refl_trans i).symm
    _ = DualWitness.transportMap P (Iso.refl Xab) X X' (DualWitness.transportMap P i X' Y' mu') :=
      DualWitness.transportMap_trans P (Iso.refl Xab) i X X' Y' mu'
    _ = lam := (congrArg (DualWitness.transportMap P (Iso.refl _) X X') hp).trans hx

set_option maxHeartbeats 4800000 in
private theorem chartIsoAt_preserves {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T] {i j : K}
    (s : T ⟶ Spec (.of F)) (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (ha : a ≫ (W i).obj.hom = s) (hb : b ≫ (W j).obj.hom = s)
    (hab : a ≫ (g i).hom.left = b ≫ (g j).hom.left) :
    let x := M.representative i
    let y := M.representative j
    let X := (dual x).pullback P a
    let Y := (dual y).pullback P b
    DualWitness.transportMap P (ofGrpIso (chartIsoAt D C P compatibility h htor
      dualityNaturality polarizationStability M g hv s a b ha hb hab)) X Y
        ((dual y).pullbackMap P b Y (doubled y)) = (dual x).pullbackMap P a X (doubled x) := by
  let z := identityComp (Classical.arbitrary (HarrisGeometricPoint T))
  let f' := testHom D C P s a ha
  let g' := testHom D C P s b hb
  let e := chartWitnessAt D C P compatibility h htor dualityNaturality polarizationStability
    M g hv s a b ha hb hab z
  exact witness_preserves_with_pulledback_duals D C P compatibility h htor
    dualityNaturality polarizationStability f' g' z (M.representative i) (M.representative j) e

set_option maxHeartbeats 9600000 in
/-- The actual Čech datum preserves the assembled doubled primitive polarization. -/
theorem coverDatum_preserves {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left) :
    PolarizedEtaleDescentCompatible P (datum M g hv G0 hRigid het) (coverW M) (coverPol M) := by
  let p := coverMap D C P g
  have : Etale p := coverMap_etale D C P g het
  let I := chartScheme D C P W
  let G := coverAb M
  let V := coverW M
  let lam := coverPol M
  let d := datum M g hv G0 hRigid het
  apply polarizedEtaleDescentCompatible_of_connectedTests P d V lam
  intro Z _ _ q
  let a := q ≫ fst p
  let b := q ≫ snd p
  let A := CoproductFactor.ofConnected a
  let B := CoproductFactor.ofConnected b
  let i := A.index
  let j := B.index
  let x := M.representative i
  let y := M.representative j
  let X := (dual x).pullback P A.map
  let Y := (dual y).pullback P B.map
  let mu := (dual x).pullbackMap P A.map X (doubled x)
  let nu := (dual y).pullbackMap P B.map Y (doubled y)
  have hsq : a ≫ p = b ≫ p := by simp only [a, b, Category.assoc, pullback.condition]
  have haBase : A.map ≫ (g i).hom.left = a ≫ p := calc
    A.map ≫ (g i).hom.left = A.map ≫ Sigma.ι I i ≫ p :=
      congrArg (fun f => A.map ≫ f) (Sigma.ι_comp_desc (fun k : K => (g k).hom.left) i).symm
    _ = (A.map ≫ Sigma.ι I i) ≫ p := (Category.assoc _ _ _).symm
    _ = a ≫ p := congrArg (fun f => f ≫ p) A.fac
  have hbBase : B.map ≫ (g j).hom.left = b ≫ p := calc
    B.map ≫ (g j).hom.left = B.map ≫ Sigma.ι I j ≫ p :=
      congrArg (fun f => B.map ≫ f) (Sigma.ι_comp_desc (fun k : K => (g k).hom.left) j).symm
    _ = (B.map ≫ Sigma.ι I j) ≫ p := (Category.assoc _ _ _).symm
    _ = b ≫ p := congrArg (fun f => f ≫ p) B.fac
  have hab : A.map ≫ (g i).hom.left = B.map ≫ (g j).hom.left :=
    haBase.trans (hsq.trans hbBase.symm)
  let s := A.map ≫ (W i).obj.hom
  have hb : B.map ≫ (W j).obj.hom = s := by
    dsimp only [s]
    rw [← Over.w (g i).hom, ← Over.w (g j).hom, ← Category.assoc, ← Category.assoc, hab]
  let u := chartAbelianIso A.fac (componentIso M i)
  let w := chartAbelianIso B.fac (componentIso M j)
  let W₁ := V.pullback P a
  let W₂ := V.pullback P b
  let e : (AbelianScheme.baseChange A.map).obj (ab x) ≅ (AbelianScheme.baseChange B.map).obj (ab y) :=
    ofGrpIso (chartIsoAt D C P compatibility h htor dualityNaturality polarizationStability
      M g hv s A.map B.map rfl hb hab)
  have hl : V.pullbackMap P a W₁ lam = DualWitness.transportMap P u W₁ X mu :=
    V.pullbackMap_chart P (dual x) (Sigma.ι I i) (componentIso M i) lam (doubled x)
      (coverPolarization_restrict D C P compatibility h htor M i) A.map a A.fac
  have hr : V.pullbackMap P b W₂ lam = DualWitness.transportMap P w W₂ Y nu :=
    V.pullbackMap_chart P (dual y) (Sigma.ι I j) (componentIso M j) lam (doubled y)
      (coverPolarization_restrict D C P compatibility h htor M j) B.map b B.fac
  have hloc : DualWitness.transportMap P e X Y nu = mu :=
    chartIsoAt_preserves D C P compatibility h htor dualityNaturality polarizationStability
      M g hv s A.map B.map rfl hb hab
  have he : ofGrpIso (pullIso q (rfl : q ≫ fst p = a) (rfl : q ≫ snd p = b) d.overlap) = u ≪≫ e ≪≫ w.symm := by
    have h₁ := (coverIsos' M g hv G0 hRigid).overlap_onTest q (rfl : q ≫ fst p = a)
      (rfl : q ≫ snd p = b) hsq
    have h₂ := (charts M g hv G0 hRigid).toConnectedTestIsos_iso (fun k => grpIso (componentIso M k)) A B hsq
    exact congrArg (ofGrpIso (A := (AbelianScheme.baseChange a).obj G)
      (B := (AbelianScheme.baseChange b).obj G)) (h₁.trans h₂)
  change DualWitness.transportMap P (ofGrpIso (pullIso q rfl rfl d.overlap)) W₁ W₂
    (V.pullbackMap P b W₂ lam) = V.pullbackMap P a W₁ lam
  rw [he, hr, DualWitness.transportMap_trans P u _ W₁ X W₂,
    DualWitness.transportMap_trans P e w.symm X Y W₂,
    DualWitness.transportMap_symm_transportMap P w W₂ Y nu, hloc, ← hl]

/-- A global polarized model with the isomorphism to the prescribed covering
object, its compatibility with the Čech datum and its polarization equation. -/
structure PolarizedCoverDescent {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAb M).toGrp) where
  abelian : AbelianScheme S.obj.left
  dualWitness : DualWitness abelian
  polarization : abelian ⟶ dualWitness.dual P
  isPolarization : dualWitness.IsPolarization P polarization
  comparison : (AbelianScheme.baseChange (coverMap D C P g)).obj abelian ≅ coverAb M
  compatible : GroupScheme.Descent.Compatible (canonicalDatum (coverMap D C P g) abelian.toGrp) d
    (AbelianScheme.groupHom comparison.hom)
  polarization_eq : DualWitness.transportMap P comparison (dualWitness.pullback P (coverMap D C P g))
    (coverW M) (coverPol M) = dualWitness.pullbackMap P (coverMap D C P g)
      (dualWitness.pullback P (coverMap D C P g)) polarization

local notation "PolarizedDescent" => PolarizedCoverDescent D C P compatibility h htor

omit [IsCMField F] [IsScalarTower ℚ F A] in
private theorem chartMap_eq {S : Bases} {K : Type} {W : K → Bases}
    (g : ∀ i, W i ⟶ S) (i : K) :
    Sigma.ι (chartScheme D C P W) i ≫ coverMap D C P g = (g i).hom.left :=
  Sigma.ι_comp_desc (fun k : K => (g k).hom.left) i

set_option maxHeartbeats 4800000 in
/-- The comparison from the global abelian scheme restricted to a chart to
that chart's original abelian scheme. -/
def PolarizedCoverDescent.comparisonAtChart {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAb M).toGrp}
    (R : PolarizedDescent M g d) (i : K) :
    (AbelianScheme.baseChange (g i).hom.left).obj R.abelian ≅ ab (M.representative i) :=
  chartAbelianIso (chartMap_eq D C P g i) R.comparison ≪≫ componentIso M i

set_option maxHeartbeats 4800000 in
/-- The chart comparison carries the doubled primitive polarization to the
pullback of the descended polarization. -/
theorem PolarizedCoverDescent.polarization_eqAtChart
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAb M).toGrp}
    (R : PolarizedDescent M g d) (i : K) :
    let V := R.dualWitness.pullback P (g i).hom.left
    R.dualWitness.pullbackMap P (g i).hom.left V R.polarization =
      DualWitness.transportMap P (PolarizedCoverDescent.comparisonAtChart D C P compatibility h htor R i)
        V (dual (M.representative i)) (doubled (M.representative i)) := by
  let r := (g i).hom.left
  let a := Sigma.ι (chartScheme D C P W) i
  let V := R.dualWitness.pullback P r
  let V' := (coverW M).pullback P a
  let e := chartAbelianIso (chartMap_eq D C P g i) R.comparison
  have h₁ : R.dualWitness.pullbackMap P r V R.polarization =
      DualWitness.transportMap P e V V' ((coverW M).pullbackMap P a V' (coverPol M)) :=
    R.dualWitness.pullbackMap_chart P (coverW M) (coverMap D C P g) R.comparison
      R.polarization (coverPol M) R.polarization_eq.symm a r (chartMap_eq D C P g i)
  have h₂ := coverPolarization_restrict D C P compatibility h htor M i
  exact h₁.trans ((congrArg (DualWitness.transportMap P e V V') h₂).trans
    (DualWitness.transportMap_trans P e (componentIso M i) V V'
      (dual (M.representative i)) (doubled (M.representative i))).symm)

set_option maxHeartbeats 4800000 in
/-- Polarized étale effectivity applied to the actual polarized Čech datum of
a compact Tate-normalized matching family. -/
def descendPolarization {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (hsurj : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x)
    (hEffect : PolarizedAbelianSchemeEtaleDescentStatement.{0}) :
    PolarizedCoverDescent D C P compatibility h htor M g (datum M g hv G0 hRigid het) := by
  let p := coverMap D C P g
  let : Etale p := coverMap_etale D C P g het
  let : Surjective p := coverMap_surjective D C P g hsurj
  let d := datum M g hv G0 hRigid het
  apply Classical.choice
  obtain ⟨A, V, lam, e, hpol, hcompat, he⟩ := hEffect P S.obj.left _ p (coverAb M) d (coverW M) (coverPol M)
    (isPolarization_coverPolarization D C P compatibility h htor M)
    (coverDatum_preserves D C P compatibility h htor dualityNaturality polarizationStability M g hv G0 hRigid het)
  exact ⟨⟨A, V, lam, hpol, e, hcompat, he⟩⟩

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
