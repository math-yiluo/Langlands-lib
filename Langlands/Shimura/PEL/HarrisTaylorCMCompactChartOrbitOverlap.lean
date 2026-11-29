import Langlands.Shimura.PEL.HarrisTaylorCMCompactChartOrbitMaps
import Langlands.Shimura.PEL.HarrisWeilFrameOrbitComparisons

/-! # Agreement of the Harris CM chart maps on geometric fibres -/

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

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})

namespace CompactTateCMDescentFamily

local notation "PolarizedDescent" => PolarizedCoverDescent D C P compatibility h htor
local notation "actionAt" => PolarizedCoverDescent.actionAtChart D C P compatibility h htor
local notation "positiveAction" => PolarizedCoverDescent.polarizedAction D C P compatibility h htor
local notation "positiveAt" => PolarizedCoverDescent.positiveActionAtChart D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "orig" M:max i:max => ((M).representative (i)).data.1
local notation "level" U:max => (hodgeLevelFunctor D C).obj U
local notation "Sub" U:max => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "fib" a:max => fiberFunctor (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
local notation "π" a:max => FundamentalGroup (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
local notation "HLevel" Z:max a:max U:max X:max => letI := auxiliaryStarRing D C
  (PolarizedWeilLevel.levelTower P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability P.square P.universality compatibility h A
    (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a) (HarrisGeometricPoint.finiteFibers a)
    htor (Z).property.torsionUnits X).obj (level U)
local notation "Raw" X:max U:max a:max => HarrisWeilRawOrbit D C P compatibility h X U a
local notation "monodromy" X:max U:max a:max => harrisWeilRawOrbitMonodromy D C P
  compatibility h htor X U a

local notation "actionIso" => PolarizedCoverDescent.actionIsoAtChart D C P compatibility h htor
local notation "chartLevel" => PolarizedCoverDescent.chartLevelIso D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "orbitBC" => PolarizedCoverDescent.chartRawOrbitEquiv D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "move" => CompactTateCMRepresentative.pointMap D C P compatibility h htor
local notation "Xof" R:max ρ:max hρ:max GG:max i₀:max => positiveAction R ρ hρ dualityNaturality GG i₀
local notation "Realization" X:max U:max s:max => letI := monodromy X U s
  DiscreteActionRealization (HarrisGeometricPoint.hom s) (HarrisGeometricPoint.finiteFibers s) (Raw X U s)
local notation "pointOrbit[" V "]" => harrisWeilRawOrbitPointEquiv D C P compatibility h htor (S := V)
local notation "imagePath" => fun {Z : Scheme.{0}} [ConnectedSpace Z] [IsLocallyNoetherian Z]
    (s t : HarrisGeometricPoint Z) =>
  Classical.choice (geometricPathExists s.hom t.hom s.finiteFibers t.finiteFibers)

local notation "Rep" => CompactTateCMRepresentative D C P compatibility h htor
local notation "pullAt" => CompactTateCMRepresentative.pullbackAt D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "ab" X:max => letI := auxiliaryStarRing D C; (X).actionObj.abelianScheme
local notation "WFrame[" V "]" => HarrisWeilFrame D C P compatibility h (Z := V)
local notation "mkOrbit[" V "]" => harrisWeilFrameOrbitMk D C P compatibility h (Z := V)
local notation "isoFrame[" V "]" => harrisWeilFrameIsogeny D C P compatibility h (Z := V)
local notation "isoLevelMk[" V "]" => harrisWeilLevelIso_raw_mk D C P compatibility h htor (Z := V)
local notation "framePointEq[" V "]" => harrisWeilFramePointEq D C P compatibility h (Z := V)
local notation "orbitPointEq[" V "]" => harrisWeilOrbitPointEq D C P compatibility h (Z := V)
local notation "chosenMultiplier" => PolarizedCoverDescent.exists_chartPolarizationMultiple D C P
  compatibility h htor dualityNaturality polarizationStability
local notation "atChart" => PolarizedCoverDescent.comparisonAtChart D C P compatibility h htor
local notation "chartMap" => PolarizedCoverDescent.chartOrbitMap D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "test" => testBase D C P
local notation "leg" => testHom D C P
local notation "connectedClasses" => unpointedClassTowerPresheaf D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "rigidity" U:max => CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h htor U
local notation "datum" => coverDatum D C P compatibility h htor dualityNaturality polarizationStability
local notation "transWitness" => transitionWitness D C P compatibility h htor
  dualityNaturality polarizationStability

local notation "frameBC[" b "," X "," Y "," a "]" =>
  Tate.weilAdelicFrameBaseChange (b) (ab X) P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.universality
    (X).hasDual (X).geometry (X).inversePoincare (X).evaluation
    (Y).hasDual (Y).geometry (Y).inversePoincare (Y).evaluation compatibility (X).polarization h
    (X).actionObj.action A (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a)
local notation "rawBC[" b "," X "," Y "," a "," V "]" =>
  Tate.weilAdelicFrameRightOrbitBaseChange (b) (ab X) P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.universality
    (X).hasDual (X).geometry (X).inversePoincare (X).evaluation
    (Y).hasDual (Y).geometry (Y).inversePoincare (Y).evaluation compatibility (X).polarization h
    (X).actionObj.action A (D.harrisHodgePELForm C) (HarrisGeometricPoint.hom a) (Sub V)

set_option maxHeartbeats 4800000 in
/-- A frame on a chart pulled back to a common test gives a frame of the
polarized global action at the image point. -/
def PolarizedCoverDescent.chartFrameToBase
    {S Z : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K)
    (f : Z ⟶ W i) (z : HarrisGeometricPoint Z.obj.left)
    (eta : WFrame[Z] (pullAt f z (M.representative i)).data.1 z) :
    WFrame[S] (Xof R ρ hρ G0 i₀) ((z.comp f.hom.left).comp (g i).hom.left) := by
  let := auxiliaryStarRing D C
  let a := z.comp f.hom.left
  let X := Xof R ρ hρ G0 i₀
  let Y := positiveAt R ρ hρ G0 i₀ i
  let B := orig M i
  let B' := (pullAt f z (M.representative i)).data.1
  let q := chosenMultiplier R ρ hρ G0 i₀ i
  let e := (actionIso R ρ hρ i).symm
  exact frameBC[(g i).hom.left, X, Y, a]
    (isoFrame[W i] B Y a q.choose e q.choose_spec.2 (frameBC[f.hom.left, B, B', z] eta))

local notation "chartFrame" => PolarizedCoverDescent.chartFrameToBase D C P compatibility h htor
  dualityNaturality polarizationStability

set_option maxHeartbeats 4800000 in
/-- The chart frame comparison is the composition of the two Tate base-change
maps with the Tate map of the inverse integral comparison. -/
theorem PolarizedCoverDescent.chartFrameToBase_apply
    {S Z : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K)
    (f : Z ⟶ W i) (z : HarrisGeometricPoint Z.obj.left)
    (eta : WFrame[Z] (pullAt f z (M.representative i)).data.1 z)
    (x : (Global.FiniteAdeles ℚ) ⊗[ℚ] A) :
    let a := z.hom ≫ f.hom.left
    (chartFrame R ρ hρ G0 i₀ i f z eta).val x =
      Tate.rationalBaseChange (g i).hom.left R.abelian (Over.mk a) (fun _ => True)
        (Langlands.AbelianScheme.Tate.rationalMap (Over.mk a) (fun _ => True) (atChart R i).inv
          (Tate.rationalBaseChange f.hom.left (ab (orig M i)) (Over.mk z.hom) (fun _ => True)
            (eta.val x))) := by
  let a := z.hom ≫ f.hom.left
  let P₁ : ℕ → Prop := fun _ => True
  let y := Tate.rationalBaseChange f.hom.left (ab (orig M i)) (Over.mk z.hom) P₁ (eta.val x)
  change Tate.rationalBaseChange (g i).hom.left R.abelian (Over.mk a) P₁
      (Tate.rationalHomMap (Over.mk a) P₁ (Rationalization.ofHom (atChart R i).inv) y) = _
  rw [Tate.rationalHomMap_ofHom]

set_option maxHeartbeats 9600000 in
/-- A representative for the pulled-back chart level gives a representative
for the chart map's evaluated orbit on the global action. -/
theorem PolarizedCoverDescent.chartFrameToBase_represents
    {S Z : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K)
    {s : HarrisGeometricPoint S.obj.left} (Q : Realization (Xof R ρ hρ G0 i₀) U s)
    (f : Z ⟶ W i) (z : HarrisGeometricPoint Z.obj.left)
    (eta : WFrame[Z] (pullAt f z (M.representative i)).data.1 z)
    (hη : (pullAt f z (M.representative i)).data.2.val =
      mkOrbit[Z] (pullAt f z (M.representative i)).data.1 U z eta) :
    let X := Xof R ρ hρ G0 i₀
    let a := z.comp f.hom.left
    let b := (g i).hom.left
    let t := a.comp b
    let := monodromy X U s
    pointOrbit[S] X U Q t ((Over.homMk (U := Over.mk t.hom) (V := Over.mk b) a.hom rfl) ≫
      chartMap R ρ hρ G0 i₀ Q i) = mkOrbit[S] X U t (chartFrame R ρ hρ G0 i₀ i f z eta) := by
  let := auxiliaryStarRing D C
  let a := z.comp f.hom.left
  let X := Xof R ρ hρ G0 i₀
  let Y := positiveAt R ρ hρ G0 i₀ i
  let B := orig M i
  let B' := (pullAt f z (M.representative i)).data.1
  let b := (g i).hom.left
  let t := a.comp b
  let := monodromy X U s
  let q := chosenMultiplier R ρ hρ G0 i₀ i
  let e := (actionIso R ρ hρ i).symm
  let p : fib (M.point i) ≅ fib a := imagePath (M.point i) a
  let l := (move (M.representative i) p).data.2
  let eta₀ := frameBC[f.hom.left, B, B', z] eta
  let r := rawBC[f.hom.left, B, B', z, U]
  have hraw : r.symm l.val = mkOrbit[Z] B' U z eta := hη
  have hl : l.val = mkOrbit[W i] B U a eta₀ :=
    (r.apply_symm_apply l.val).symm.trans (congrArg r hraw)
  have hi : (chartLevel R ρ hρ G0 i₀ i a l).val =
      mkOrbit[W i] Y U a (isoFrame[W i] B Y a q.choose e q.choose_spec.2 eta₀) :=
    isoLevelMk[W i] B Y a q.choose U e q.choose_spec.2 l eta₀ hl
  have hchart : pointOrbit[S] X U Q t
      (Over.homMk (U := Over.mk t.hom) (V := Over.mk b) a.hom rfl ≫ chartMap R ρ hρ G0 i₀ Q i) =
      orbitBC R ρ hρ G0 i₀ i a (chartLevel R ρ hρ G0 i₀ i a l).val :=
    PolarizedCoverDescent.chartOrbitMap_eval D C P compatibility h htor dualityNaturality
      polarizationStability R ρ hρ G0 i₀ Q i p
  have hframe : orbitBC R ρ hρ G0 i₀ i a (chartLevel R ρ hρ G0 i₀ i a l).val =
      mkOrbit[S] X U t (chartFrame R ρ hρ G0 i₀ i f z eta) :=
    congrArg (orbitBC R ρ hρ G0 i₀ i a) hi
  exact hchart.trans hframe

set_option maxHeartbeats 12000000 in
/-- The chart maps agree at the point of every common connected test. -/
theorem PolarizedCoverDescent.chartOrbitMaps_matchAtTest
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het)) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (i₀ : K) {s : HarrisGeometricPoint S.obj.left} (Q : Realization (Xof R ρ hρ G0 i₀) U s)
    {T : Scheme.{0}} [IsLocallyNoetherian T] [ConnectedSpace T] (i j : K)
    (a : T ⟶ (W i).obj.left) (b : T ⟶ (W j).obj.left)
    (hab : a ≫ (g i).hom.left = b ≫ (g j).hom.left) (z : HarrisGeometricPoint T) :
    let := monodromy (Xof R ρ hρ G0 i₀) U s
    z.hom ≫ a ≫ (chartMap R ρ hρ G0 i₀ Q i).left =
      z.hom ≫ b ≫ (chartMap R ρ hρ G0 i₀ Q j).left := by
  let := auxiliaryStarRing D C
  let X := Xof R ρ hρ G0 i₀
  let := monodromy X U s
  let f := (g i).hom.left
  let k := (g j).hom.left
  let r := a ≫ (W i).obj.hom
  have hb : b ≫ (W j).obj.hom = r := by
    dsimp only [r]
    rw [← Over.w (g i).hom, ← Over.w (g j).hom, ← Category.assoc, ← Category.assoc, hab]
  let Z := test r
  let a₀ : Z ⟶ W i := leg r a rfl
  let b₀ : Z ⟶ W j := leg r b hb
  let l := pullAt a₀ z (M.representative i)
  let m := pullAt b₀ z (M.representative j)
  let w := transWitness M g hv r a b rfl hb hab z
  obtain ⟨eta, heta⟩ := Quotient.exists_rep l.data.2.val
  have hl : l.data.2.val = mkOrbit[Z] l.data.1 U z eta := heta.symm
  let theta := isoFrame[Z] l.data.1 m.data.1 z w.multiplier w.rationalIso w.polarization eta
  have hm : m.data.2.val = mkOrbit[Z] m.data.1 U z theta :=
    (congrArg Subtype.val w.level).symm.trans
      (isoLevelMk[Z] l.data.1 m.data.1 z w.multiplier U w.rationalIso w.polarization l.data.2 eta hl)
  let u : (AbelianScheme.baseChange a).obj (ab (orig M i)) ≅
      (AbelianScheme.baseChange b).obj (ab (orig M j)) := w.integralIso
  have hsq : (AbelianScheme.baseChange a).mapIso (atChart R i) ≪≫ u =
      AbelianScheme.baseChangeSquareIso f k a b hab R.abelian ≪≫
        (AbelianScheme.baseChange b).mapIso (atChart R j) :=
    PolarizedCoverDescent.comparisonAtChart_square D C P compatibility h htor
      dualityNaturality polarizationStability g hv G0 hRigid het R r a b rfl hb hab z
  let t₁ := (z.comp a).comp f
  let t₂ := (z.comp b).comp k
  have hpoint : t₁.hom = t₂.hom := (Category.assoc z.hom a f).trans
    ((congrArg (z.hom ≫ ·) hab).trans (Category.assoc z.hom b k).symm)
  let F₁ : WFrame[S] X t₁ := chartFrame R ρ hρ G0 i₀ i a₀ z eta
  let F₂ : WFrame[S] X t₂ := chartFrame R ρ hρ G0 i₀ j b₀ z theta
  let P₁ : ℕ → Prop := fun _ => True
  have hframes : framePointEq[S] X hpoint F₁ = F₂ := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have ht : theta.val x = Langlands.AbelianScheme.Tate.rationalMap (Over.mk z.hom) P₁ u.hom (eta.val x) := by
      change Tate.rationalHomMap (Over.mk z.hom) P₁
        (RationalAlgebraAction.underlyingIso w.rationalIso).hom (eta.val x) = _
      have he : (RationalAlgebraAction.underlyingIso w.rationalIso).hom =
          Rationalization.ofHom u.hom := w.hom_eq.symm
      let applyTate (r : Hom0 ((AbelianScheme.baseChange a).obj (ab (orig M i)))
          ((AbelianScheme.baseChange b).obj (ab (orig M j)))) :=
        Tate.rationalHomMap (Over.mk z.hom) P₁ r (eta.val x)
      exact (congrArg applyTate he).trans
        (LinearMap.congr_fun (Tate.rationalHomMap_ofHom (Over.mk z.hom) P₁ u.hom) (eta.val x))
    have h₁ := PolarizedCoverDescent.chartFrameToBase_apply D C P compatibility h htor
      dualityNaturality polarizationStability R ρ hρ G0 i₀ i a₀ z eta x
    have h₂ := PolarizedCoverDescent.chartFrameToBase_apply D C P compatibility h htor
      dualityNaturality polarizationStability R ρ hρ G0 i₀ j b₀ z theta x
    have hT := Tate.rationalBaseChange_chart_square R.abelian P₁ f k a b hab z.hom
      (atChart R i) (atChart R j) u hsq (eta.val x)
    rw [← ht] at hT
    exact (harrisWeilFramePointEq_apply D C P compatibility h (Z := S) X hpoint F₁ x).trans
      ((congrArg (Tate.rationalTestEq R.abelian P₁ hpoint) h₁).trans (hT.trans h₂.symm))
  let L₁ : Over.mk t₁.hom ⟶ Q.over := Over.homMk (U := Over.mk t₁.hom) (V := Over.mk f)
    (z.hom ≫ a) rfl ≫ chartMap R ρ hρ G0 i₀ Q i
  let L₂ : Over.mk t₂.hom ⟶ Q.over := Over.homMk (U := Over.mk t₂.hom) (V := Over.mk k)
    (z.hom ≫ b) rfl ≫ chartMap R ρ hρ G0 i₀ Q j
  have hr₁ : pointOrbit[S] X U Q t₁ L₁ = mkOrbit[S] X U t₁ F₁ :=
    PolarizedCoverDescent.chartFrameToBase_represents D C P compatibility h htor
      dualityNaturality polarizationStability R ρ hρ G0 i₀ i Q a₀ z eta hl
  have hr₂ : pointOrbit[S] X U Q t₂ L₂ = mkOrbit[S] X U t₂ F₂ :=
    PolarizedCoverDescent.chartFrameToBase_represents D C P compatibility h htor
      dualityNaturality polarizationStability R ρ hρ G0 i₀ j Q b₀ z theta hm
  have horbit : (orbitPointEq[S] X U hpoint) (pointOrbit[S] X U Q t₁ L₁) =
      pointOrbit[S] X U Q t₂ L₂ := by
    calc
      _ = (orbitPointEq[S] X U hpoint) (mkOrbit[S] X U t₁ F₁) :=
        congrArg (orbitPointEq[S] X U hpoint) hr₁
      _ = mkOrbit[S] X U t₂ (framePointEq[S] X hpoint F₁) :=
        harrisWeilOrbitPointEq_mk D C P compatibility h (Z := S) X U hpoint F₁
      _ = mkOrbit[S] X U t₂ F₂ := congrArg (mkOrbit[S] X U t₂) hframes
      _ = _ := hr₂.symm
  have he := harrisWeilRawOrbitPointEquiv_hom_eq D C P compatibility h htor (Z := S)
    X U Q hpoint L₁ L₂ horbit
  change (z.hom ≫ a) ≫ (chartMap R ρ hρ G0 i₀ Q i).left =
    (z.hom ≫ b) ≫ (chartMap R ρ hρ G0 i₀ Q j).left at he
  simpa only [Category.assoc] using he

set_option maxHeartbeats 3600000 in
/-- At two points over the same geometric base point, the two chart maps
have equal composites with the geometric point maps. -/
theorem PolarizedCoverDescent.chartOrbitMaps_match
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    (het : ∀ i, Etale (g i).hom.left)
    (R : PolarizedDescent M g (datum M g hv G0 hRigid het)) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (i₀ : K) {s : HarrisGeometricPoint S.obj.left} (Q : Realization (Xof R ρ hρ G0 i₀) U s)
    (i j : K) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (a : Spec (.of Ω) ⟶ (W i).obj.left) (b : Spec (.of Ω) ⟶ (W j).obj.left)
    (hab : a ≫ (g i).hom.left = b ≫ (g j).hom.left) :
    let := monodromy (Xof R ρ hρ G0 i₀) U s
    a ≫ (chartMap R ρ hρ G0 i₀ Q i).left = b ≫ (chartMap R ρ hρ G0 i₀ Q j).left := by
  let : ConnectedSpace (Spec (.of Ω)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum Ω))
  let : IsLocallyNoetherian (Spec (.of Ω)) := inferInstance
  let z := HarrisGeometricPoint.mk Ω (𝟙 (Spec (.of Ω)))
  have he := PolarizedCoverDescent.chartOrbitMaps_matchAtTest D C P compatibility h htor
    dualityNaturality polarizationStability g hv G0 hRigid het R ρ hρ i₀ Q i j a b hab z
  simpa only [z, HarrisGeometricPoint.hom, Category.id_comp] using he

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
