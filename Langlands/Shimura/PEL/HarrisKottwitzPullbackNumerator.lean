import Langlands.Shimura.PEL.HarrisKottwitzGenericPolarizedAction
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalBaseChange
import Langlands.Shimura.PEL.HarrisPolarizedClassBaseChange

/-! # Pullback of a polarization numerator on the generic fibre -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL HarrisPolarizedWeilLevel HarrisTaylorCMWeilLevel
open GroupScheme.Tate (Index)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {S T : Scheme.{0}} [IsLocallyNoetherian T]
    {bS : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {bT : T ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    (b : T ⟶ S) (hb : b ≫ bS = bT)
    (X : HarrisKottwitzPrimeLocalTuple Dat P bS) (u : PolarizationNumerator X)

local notation "B" => X.abelian
local notation "W" => X.dualWitness
local notation "W'" => (W).pullback P b
local notation "X'" => X.pullbackOver b hb

/-- The actual pullback of a positive polarization numerator is a numerator
for the localized pullback, with the original prime-to-`p` denominator. -/
def PolarizationNumerator.pullbackOver : PolarizationNumerator X' := by
  let μ := (W).pullbackMap P b W' u.numerator
  have hpol : (W').IsPolarization P μ :=
    P.polarizationBaseChange P.preservation P.square P.universality P.stability P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility
      S T b B (W).hasDual (W).geometry (W).inverseBundle (W).evaluation
      (W').hasDual (W').geometry (W').inverseBundle (W').evaluation u.numerator u.isPolarization
  refine ⟨u.denominator, μ, u.coprime, hpol, ⟨hpol.1, ?_⟩, ?_⟩
  · have hdeg := u.isPrimeToPIsogeny
    let : IsFinite (hom u.numerator) := hdeg.1.1
    let : Flat (hom u.numerator) := hdeg.1.2.1
    have hb' := hdeg.1.baseChange b
    let : IsFinite (hom ((baseChange b).map u.numerator)) := hb'.1
    let : Flat (hom ((baseChange b).map u.numerator)) := hb'.2.1
    let e := underlyingSchemeIso ((W).baseChangeIso P b W')
    intro y
    change ((hom μ).finrank y).Coprime p
    rw [show μ = (baseChange b).map u.numerator ≫ ((W).baseChangeIso P b W').hom from rfl, hom_comp]
    change ((hom ((baseChange b).map u.numerator) ≫ e.hom).finrank y).Coprime p
    rw [finrank_comp_iso _ e, Scheme.Hom.finrank_of_isPullback _ _ _ _
      (hom_baseChange_isPullback b u.numerator)]
    exact hdeg.2 _
  · change (u.denominator : PrimeLocalIntegers p) •
      (W).pullbackPMap P p b W' X.polarization = homToHomP p μ
    rw [← map_smul, u.numerator_eq, homToHomP_apply, DualWitness.pullbackPMap_tmul]
    rfl

/-- Use the pullback of each actual dual witness as the changed dual
presentation for the rational polarized base change. -/
def genericPullbackDualData (D : CentralSimpleUnitaryData E K A n)
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (P : Prerequisites.{0}) (b : T ⟶ S)
    (Y : PositivePolarizedAction D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality (S := S)) :
    PositivePullbackDualData D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality b Y := by
  letI := auxiliaryStarRing D C
  let WY : DualWitness Y.actionObj.abelianScheme :=
    ⟨Y.hasDual, Y.geometry, Y.inversePoincare, Y.evaluation⟩
  let Wb := WY.pullback P b
  exact ⟨Wb.hasDual, Wb.geometry, Wb.inverseBundle, Wb.evaluation, Wb.additivity P Wb⟩

variable (s : S ⟶ Spec (.of K)) (t : T ⟶ Spec (.of K))
    (hS : Nonempty S) (hT : Nonempty T)

local notation "Y" => X.toGenericPolarizedAction s hS u
local notation "B'" => (baseChange b).obj B
local notation "i" => X.rationalAction

set_option maxHeartbeats 1300000 in
/-- The polarized rational pullback with the pulled-back dual witness is
the rationalization using the pulled-back integral numerator. -/
theorem framedGenericPolarizedActionBaseChange_eq
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (h : RationalProfiniteIntegerAdeleComparison) (a : HarrisGeometricPoint T)
    (hf : Nonempty (letI := scalarExtensionAlgebraModule A A (FiniteAdeles ℚ)
      Tate.AdelicFrame B h i ((FiniteAdeles ℚ) ⊗[ℚ] A) (a.hom ≫ b))) :
    framedPositiveActionBaseChange D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality
      dualityNaturality P.polarizationBaseChange b Y (W').hasDual (W').geometry
      (W').inverseBundle (W').evaluation ((W').additivity P W') h a.hom hf =
    (X').toGenericPolarizedAction t hT (u.pullbackOver b hb) := by
  let := auxiliaryStarRing D C
  unfold framedPositiveActionBaseChange toGenericPolarizedAction
  congr 1
  · exact congrArg (RationalAlgebraAction.of B') (X.rationalAction_pullbackOver b hb).symm
  all_goals exact proof_irrel_heq _ _

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
