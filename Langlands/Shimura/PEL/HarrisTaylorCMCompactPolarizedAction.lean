import Langlands.Shimura.PEL.HarrisTaylorCMCompactAction
import Langlands.AlgebraicGeometry.Picard.IntegralDualPullback
import Langlands.AlgebraicGeometry.Picard.RelativeDualSchemeMapAdditivityProof

/-! # The faithful polarized action on the descended Harris CM abelian scheme -/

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

section Reflection

variable (P : Prerequisites.{0}) {S T : Scheme.{0}} (b : T ⟶ S)
  {B : AbelianScheme S} (V : DualWitness B) (W : DualWitness ((AbelianScheme.baseChange b).obj B))
  (addS : DualSchemeMapAdditivity P.preservation P.stability B B V.hasDual V.hasDual)
  (addT : DualSchemeMapAdditivity P.preservation P.stability ((AbelianScheme.baseChange b).obj B)
    ((AbelianScheme.baseChange b).obj B) W.hasDual W.hasDual)

local notation "B'" => Functor.obj (AbelianScheme.baseChange b) B
local notation "DS" => V.dual P
local notation "DS'" => Functor.obj (AbelianScheme.baseChange b) DS
local notation "DT" => W.dual P
local notation "dualS" => dualHom0 P.preservation P.composition P.unitCoherence P.associativity
  P.comparison P.symmetry P.stability V.hasDual V.hasDual addS V.inverseBundle V.evaluation
  V.inverseBundle V.evaluation V.geometry V.geometry
local notation "dualT" => dualHom0 P.preservation P.composition P.unitCoherence P.associativity
  P.comparison P.symmetry P.stability W.hasDual W.hasDual addT W.inverseBundle W.evaluation
  W.inverseBundle W.evaluation W.geometry W.geometry
local notation "CompatS" => IsInvolutionCompatible P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability V.hasDual addS V.inverseBundle V.evaluation V.geometry
local notation "CompatT" => IsInvolutionCompatible P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual addT W.inverseBundle W.evaluation W.geometry

private theorem involutionCompatible_of_faithful_pullback
    (naturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (hinj : Function.Injective (rationalBaseChangeHom b (A := B) (B := DS)))
    {R : Type} [Ring R] [StarRing R] (ρ : R →+* End0 B) (lam : B ⟶ DS)
    (hc : CompatT ((rationalBaseChangeEnd b B).toRingHom.comp ρ) (homToHom0 (V.pullbackMap P b W lam))) :
    CompatS ρ (homToHom0 lam) := by
  intro r
  let e := (rationalization T).mapIso (V.baseChangeIso P b W)
  let L := homToHom0 lam
  let L' := rationalBaseChangeHom b L
  let x := (ρ r).asHom
  let y := (ρ (star r)).asHom
  let x' := rationalBaseChangeHom b x
  let y' := rationalBaseChangeHom b y
  let c : Hom0 DS' DT := e.hom
  have hp : homToHom0 (V.pullbackMap P b W lam) = comp0 B' DS' DT L' c := by
    calc
      _ = comp0 B' DS' DT (homToHom0 ((AbelianScheme.baseChange b).map lam)) c := (comp0_homToHom0 _ _).symm
      _ = _ := congrArg (fun f : Hom0 B' DS' => comp0 B' DS' DT f c)
        (rationalBaseChangeHom_ofHom b lam).symm
  have hnat : comp0 DS' DS' DT (rationalBaseChangeHom b (dualS y)) c =
      comp0 DS' DT DT c (dualT y') :=
    dualHom0_baseChange_of_naturality P.preservation P.stability P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.universality P.compatibility b B
      V.hasDual V.geometry V.inverseBundle V.evaluation W.hasDual W.geometry W.inverseBundle W.evaluation
      B V.hasDual V.geometry V.inverseBundle V.evaluation W.hasDual W.geometry W.inverseBundle W.evaluation
      addS addT naturality y
  have hchart := hc r
  change comp0 B' B' DT x' (homToHom0 (V.pullbackMap P b W lam)) =
    comp0 B' DT DT (homToHom0 (V.pullbackMap P b W lam)) (dualT y') at hchart
  rw [hp, ← comp0_assoc, comp0_assoc _ c, ← hnat, ← comp0_assoc] at hchart
  change comp0 B B DS x L = comp0 B DS DS L (dualS y)
  apply hinj
  apply (cancel_mono e.hom).mp
  change comp0 B' DS' DT (rationalBaseChangeHom b (comp0 B B DS x L)) c =
    comp0 B' DS' DT (rationalBaseChangeHom b (comp0 B DS DS L (dualS y))) c
  have hl : rationalBaseChangeHom b (comp0 B B DS x L) = comp0 B' B' DS' x' L' :=
    rationalBaseChangeHom_comp b x L
  have hr : rationalBaseChangeHom b (comp0 B DS DS L (dualS y)) =
      comp0 B' DS' DS' L' (rationalBaseChangeHom b (dualS y)) :=
    rationalBaseChangeHom_comp b L (dualS y)
  exact (congrArg (fun f : Hom0 B' DS' => comp0 B' DS' DT f c) hl).trans
    (hchart.trans (congrArg (fun f : Hom0 B' DS' => comp0 B' DS' DT f c) hr.symm))

end Reflection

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

namespace CompactTateCMDescentFamily

local notation "PolarizedDescent" => PolarizedCoverDescent D C P compatibility h htor
local notation "atChart" => PolarizedCoverDescent.comparisonAtChart D C P compatibility h htor
local notation "actionAt" => PolarizedCoverDescent.actionAtChart D C P compatibility h htor
local notation "PObj" T:max => PositivePolarizedAction D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := T)
local notation "polObj" x:max => (x).data.1
local notation "ab" X:max => letI := auxiliaryStarRing D C; (X).actionObj.abelianScheme
local notation "dual" X:max => letI := auxiliaryStarRing D C; PolarizedWeilLevel.PolarizedAction.dualWitness P (X)
local notation "addDual" W:max => relativeDualSchemeMapAdditivity P.preservation P.stability _ _ _ (W).hasDual (W).hasDual
local notation:max "Compatible" W:max add:max => IsInvolutionCompatible P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability (W).hasDual (add)
  (W).inverseBundle (W).evaluation (W).geometry

set_option maxHeartbeats 3600000 in
private theorem involutionCompatible_atChart
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (i : K) :
    let := auxiliaryStarRing D C
    let b := (g i).hom.left
    let V := R.dualWitness.pullback P b
    Compatible V (addDual V) ((rationalBaseChangeEnd b R.abelian).toRingHom.comp ρ.toRingHom)
      (homToHom0 (R.dualWitness.pullbackMap P b V R.polarization)) := by
  let := auxiliaryStarRing D C
  let b := (g i).hom.left
  let V := R.dualWitness.pullback P b
  let X := polObj (M.representative i)
  let W' := dual X
  let e := atChart R i
  let a := (rationalBaseChangeEnd b R.abelian).toRingHom.comp ρ.toRingHom
  let addV := addDual V
  let addVW := relativeDualSchemeMapAdditivity P.preservation P.stability (W i).obj.left
    ((AbelianScheme.baseChange b).obj R.abelian) (ab X) V.hasDual W'.hasDual
  let lam : ab X ⟶ W'.dual P := CompactTateCMRepresentative.doubledPrimitivePolarization
    D C P compatibility h htor (M.representative i)
  obtain ⟨q, _, hq⟩ := CompactTateCMRepresentative.exists_doubledPrimitivePolarization_multiple
    D C P compatibility h htor (M.representative i)
  have hlocal : Compatible W' X.dualEndAdditivity X.actionObj.action.toRingHom (homToHom0 lam) := by
    have hq' : homToHom0 lam = (q : ℚ) • homToHom0 X.polarization := hq
    apply (congrArg (fun u : Hom0 (ab X) (W'.dual P) =>
      Compatible W' X.dualEndAdditivity X.actionObj.action.toRingHom u) hq').mpr
    exact IsInvolutionCompatible.smul P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability W'.hasDual X.dualEndAdditivity W'.inverseBundle
      W'.evaluation W'.geometry X.involutionCompatible (q : ℚ)
  let f := PolarizedCoverDescent.actionIsoAtChart D C P compatibility h htor R ρ hρ i
  have hf (x : A) : comp0 _ _ _ (a x).asHom (homToHom0 e.hom) =
      comp0 _ _ _ (homToHom0 e.hom) (X.actionObj.action x).asHom :=
    RationalAlgebraAction.intertwines f.hom x
  have hp := IsInvolutionCompatible.rationalDualPullback P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability V.hasDual W'.hasDual
    V.geometry W'.geometry V.inverseBundle V.evaluation W'.inverseBundle W'.evaluation
    addVW addV X.dualEndAdditivity a X.actionObj.action.toRingHom (homToHom0 e.hom) hf
    (homToHom0 lam) hlocal
  have hrat := homToHom0_integralDualPullback P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability V.hasDual W'.hasDual V.geometry W'.geometry
    V.inverseBundle V.evaluation W'.inverseBundle W'.evaluation addVW e.hom lam
  have hpol : R.dualWitness.pullbackMap P b V R.polarization =
      integralDualPullback P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability V.hasDual W'.hasDual V.geometry W'.geometry
        V.inverseBundle V.evaluation W'.inverseBundle W'.evaluation e.hom lam :=
    PolarizedCoverDescent.polarization_eqAtChart D C P compatibility h htor R i
  have he := (congrArg (homToHom0 (A := (AbelianScheme.baseChange b).obj R.abelian)
    (B := V.dual P)) hpol).trans hrat
  exact (congrArg (fun u : Hom0 ((AbelianScheme.baseChange b).obj R.abelian) (V.dual P) =>
    Compatible V addV a u) he).mpr hp

private theorem descendedAction_injective
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (i : K) : Function.Injective ρ := by
  let := auxiliaryStarRing D C
  let f := PolarizedCoverDescent.actionIsoAtChart D C P compatibility h htor R ρ hρ i
  have hf := RationalAlgebraAction.action_injective_of_iso f.symm
    (show Function.Injective (polObj (M.representative i)).actionObj.action from
      (polObj (M.representative i)).faithful)
  intro x y he
  apply hf
  exact congrArg (rationalBaseChangeEnd (g i).hom.left R.abelian) he

set_option maxHeartbeats 3600000 in
/-- Equip the descended polarized abelian scheme with its faithful rational action.
Its involution equation follows from that on one covering chart. -/
def PolarizedCoverDescent.polarizedAction
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (naturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i : K) : PObj S.obj.left := by
  letI := auxiliaryStarRing D C
  let V := R.dualWitness
  let b := (g i).hom.left
  let W' := V.pullback P b
  refine
    { actionObj := RationalAlgebraAction.of R.abelian ρ
      hasDual := V.hasDual
      geometry := V.geometry
      inversePoincare := V.inverseBundle
      evaluation := V.evaluation
      dualEndAdditivity := addDual V
      polarization := R.polarization
      isPolarization := R.isPolarization
      faithful := descendedAction_injective D C P compatibility h htor R ρ hρ i
      involutionCompatible := ?_ }
  let z := Classical.arbitrary (HarrisGeometricPoint (W i).obj.left)
  have hinj : Function.Injective (rationalBaseChangeHom b (A := R.abelian) (B := V.dual P)) :=
    rationalBaseChangeHom_injective_of_geometricPoint G0 S.property.torsionUnits b z.hom R.abelian (V.dual P)
  exact involutionCompatible_of_faithful_pullback P b V W' (addDual V) (addDual W') naturality hinj
    ρ.toRingHom R.polarization (involutionCompatible_atChart D C P compatibility h htor R ρ hρ i)

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
