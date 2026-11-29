import Langlands.Shimura.PEL.HarrisTaylorCMCompactLie

/-! # Polarized comparisons with the original Harris CM charts -/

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

local notation "PObj" Z:max => PositivePolarizedAction D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := Z)
local notation "dual" X:max => letI := auxiliaryStarRing D C
  PolarizedWeilLevel.PolarizedAction.dualWitness P (X)
local notation "act" X:max => letI := auxiliaryStarRing D C; (X).actionObj
local notation "pol" X:max => letI := auxiliaryStarRing D C; (X).polarization
local notation "changedDualData" => unpointedPullbackDualData D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})

set_option maxHeartbeats 2400000 in
private def positiveActionPullback_of_faithful {S T : Scheme.{0}} (b : T ⟶ S) (X : PObj S)
    (V : PositivePullbackDualData D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality b X)
    (hf : Function.Injective ((RationalAlgebraAction.pullback b).obj (act X)).action) : PObj T := by
  let := auxiliaryStarRing D C
  let B := (act X).abelianScheme
  let W := dual X
  let V' : DualWitness ((AbelianScheme.baseChange b).obj B) :=
    ⟨V.hasDual, V.geometry, V.inversePoincare, V.evaluation⟩
  refine
    { actionObj := (RationalAlgebraAction.pullback b).obj X.actionObj
      hasDual := V.hasDual
      geometry := V.geometry
      inversePoincare := V.inversePoincare
      evaluation := V.evaluation
      dualEndAdditivity := V.dualEndAdditivity
      polarization := W.pullbackMap P b V' (pol X)
      isPolarization := ?_
      faithful := hf
      involutionCompatible := ?_ }
  · exact polarizationStability P.preservation P.square P.universality P.stability P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility S T b B
      W.hasDual W.geometry W.inverseBundle W.evaluation V.hasDual V.geometry V.inversePoincare
      V.evaluation X.polarization X.isPolarization
  · have hp := IsInvolutionCompatible.baseChange_of_naturality P.preservation P.stability P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.universality P.compatibility b B
      W.hasDual W.geometry W.inverseBundle W.evaluation V.hasDual V.geometry V.inversePoincare
      V.evaluation X.dualEndAdditivity V.dualEndAdditivity dualityNaturality X.involutionCompatible
    erw [rationalDualBaseChangeHom_homToHom0] at hp
    exact hp

namespace CompactTateCMDescentFamily

local notation "PolarizedDescent" => PolarizedCoverDescent D C P compatibility h htor
local notation "atChart" => PolarizedCoverDescent.comparisonAtChart D C P compatibility h htor
local notation "actionAt" => PolarizedCoverDescent.actionAtChart D C P compatibility h htor
local notation "actionIso" => PolarizedCoverDescent.actionIsoAtChart D C P compatibility h htor
local notation "positiveAction" => PolarizedCoverDescent.polarizedAction D C P compatibility h htor
local notation "pairAdd" Z:max => (Z).property.pairAdditivity

set_option maxHeartbeats 3600000 in
/-- Restrict the global polarized action using the dual presentation of the
original Harris class pullback. The equivariant chart comparison supplies
faithfulness of the restricted action. -/
def PolarizedCoverDescent.positiveActionAtChart
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K) : PObj (W i).obj.left := by
  let X := positiveAction R ρ hρ dualityNaturality G0 i₀
  let e := actionIso R ρ hρ i
  let := auxiliaryStarRing D C
  have hf : Function.Injective ((RationalAlgebraAction.pullback (g i).hom.left).obj (act X)).action :=
    RationalAlgebraAction.action_injective_of_iso e.symm (M.representative i).data.1.faithful
  exact positiveActionPullback_of_faithful D C P dualityNaturality polarizationStability
    (g i).hom.left X (changedDualData (g i) X) hf

private theorem transportMap_pulledPolarization
    {T T' : Scheme.{0}} (b : T' ⟶ T) {B : AbelianScheme T} {B' : AbelianScheme T'}
    (W : DualWitness B) (V V' : DualWitness ((AbelianScheme.baseChange b).obj B))
    (W' : DualWitness B') (e : (AbelianScheme.baseChange b).obj B ≅ B')
    (lam : B ⟶ W.dual P) (mu : B' ⟶ W'.dual P)
    (hpol : W.pullbackMap P b V lam = DualWitness.transportMap P e V W' mu) :
    DualWitness.transportMap P e.symm W' V' (W.pullbackMap P b V' lam) = mu := by
  let j := Iso.refl ((AbelianScheme.baseChange b).obj B)
  let T₁ := DualWitness.transportMap P j V' V
  have h₁ : T₁ (W.pullbackMap P b V lam) = W.pullbackMap P b V' lam :=
    W.pullbackMap_transport_refl P b V' V lam
  have h₂ : T₁ (DualWitness.transportMap P e V W' mu) = DualWitness.transportMap P e V' W' mu := by
    calc
      _ = DualWitness.transportMap P (j ≪≫ e) V' W' mu :=
        (DualWitness.transportMap_trans P j e V' V W' mu).symm
      _ = _ := congrArg (fun f => DualWitness.transportMap P f V' W' mu) (Iso.refl_trans e)
  have h₃ := h₁.symm.trans ((congrArg T₁ hpol).trans h₂)
  exact (congrArg (DualWitness.transportMap P e.symm W' V') h₃).trans
    (DualWitness.transportMap_symm_transportMap P e V' W' mu)

set_option maxHeartbeats 4800000 in
/-- The inverse chart comparison pulls the descended polarization back to a
positive rational multiple of the original chart polarization. -/
theorem PolarizedCoverDescent.exists_chartPolarizationMultiple
    {S : Bases} {K : Type} {W : K → Bases} {U : HarrisLevel D}
    {v : ∀ i, (tower (W i)).obj U} {M : DescentFamily W U v} {g : ∀ i, W i ⟶ S}
    {d : GroupScheme.Descent.Datum (coverMap D C P g) (coverAbelian D C P compatibility h htor M).toGrp}
    (R : PolarizedDescent M g d) (ρ : A →ₐ[ℚ] End0 R.abelian)
    (hρ : ∀ i, (rationalBaseChangeEnd (g i).hom.left R.abelian).comp ρ = actionAt R i)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (i₀ i : K) :
    let := auxiliaryStarRing D C
    let Y := PolarizedCoverDescent.positiveActionAtChart D C P compatibility h htor dualityNaturality
      polarizationStability R ρ hρ G0 i₀ i
    let X := (M.representative i).data.1
    ∃ q : ℚˣ, 0 < (q : ℚ) ∧
      PolarizedWeilLevel.Multiple P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability P.square P.universality (pairAdd (W i)) X Y q (actionIso R ρ hρ i).symm := by
  let := auxiliaryStarRing D C
  let Y := PolarizedCoverDescent.positiveActionAtChart D C P compatibility h htor dualityNaturality
    polarizationStability R ρ hρ G0 i₀ i
  let X := (M.representative i).data.1
  let b := (g i).hom.left
  let V := R.dualWitness.pullback P b
  let e := atChart R i
  let mu := CompactTateCMRepresentative.doubledPrimitivePolarization D C P compatibility h htor (M.representative i)
  obtain ⟨q, hq, hq'⟩ := CompactTateCMRepresentative.exists_doubledPrimitivePolarization_multiple
    D C P compatibility h htor (M.representative i)
  have hpol : R.dualWitness.pullbackMap P b V R.polarization =
      DualWitness.transportMap P e V (dual X) mu :=
    PolarizedCoverDescent.polarization_eqAtChart D C P compatibility h htor R i
  have htrans : DualWitness.transportMap P e.symm (dual X) (dual Y) (pol Y) = mu :=
    transportMap_pulledPolarization P b R.dualWitness V (dual Y) (dual X) e R.polarization mu hpol
  refine ⟨q, hq, ?_⟩
  have hrat := homToHom0_integralDualPullback P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability X.hasDual Y.hasDual X.geometry Y.geometry
    X.inversePoincare X.evaluation Y.inversePoincare Y.evaluation ((W i).property.pairAdditivity X Y) e.inv (pol Y)
  exact hrat.symm.trans ((congrArg (fun f : (act X).abelianScheme ⟶ (dual X).dual P => homToHom0 f) htrans).trans hq')

end CompactTateCMDescentFamily

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
