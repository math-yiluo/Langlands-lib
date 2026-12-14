import Langlands.Shimura.Unitary.HarrisClozelCentralizerConjugation
import Langlands.Shimura.Unitary.HarrisClozelChartFibreMatching
import Langlands.Shimura.Unitary.KottwitzRegularCentralizerTorus

noncomputable section

open CategoryTheory NumberField MeasureTheory Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality
open CentralSimpleUnitaryData (unitaryLevel)
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

local notation "H" => LinearPoints K n p
local notation "U" => UnitaryPoints p D

variable {gamma : UnitaryPoints p D} (hreg : IsUnitaryRegularSemisimple c gamma)
  (hc : HasCommutativeTestCentralizers gamma)
  (M : CentralizerModelOn (unitaryCentralizerOn D gamma))

/-- The reference model with its point coordinates transported to an ordinary representative. -/
def ordinaryChartModel {x : U} (hx : IsUnitaryStablyConjugate gamma x) :
    CentralizerModelOn (unitaryCentralizerOn D x) :=
  let h := (isUnitaryStablyConjugate_iff_chartConjugate c hreg x).mp hx
  conjugateChartModel M (linearUnit c h.choose) (chartConjugation_ordinaryTest c hc h.choose_spec)

/-- The reference model with its point coordinates transported to a twisted representative. -/
def twistedChartModel {δ : H} (hδ : IsUnitaryNormOf c gamma δ) :
    CentralizerModelOn (linearCentralizerOn c δ) :=
  let h := (isUnitaryNormOf_iff_chartConjugate c hreg δ).mp hδ
  conjugateChartModel M (linearUnit c h.choose) (chartConjugation_twistedTest c hc h.choose_spec)

include hc hreg in
/-- At a regular semisimple point admitting the commutative reference model and with
commutative test commutants, the signed identity implies the unsigned chart identity. -/
theorem isChartOrbitalMatch_of_signed (hss : IsUnitarySemisimple gamma)
    (hm : HasCommutativeModel (unitaryCentralizerOn D gamma))
    {f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c)}
    {φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)}
    (hf : UnitaryStableMatching c f φ) (mH : Measure H) (mU : Measure U)
    [mH.IsHaarMeasure] [mU.IsHaarMeasure] [mH.IsMulRightInvariant] [mU.IsMulRightInvariant]
    (hH : mH (linearLevel K n p : Set H) = 1) (hU : mU (unitaryLevel c : Set U) = 1) :
    IsChartOrbitalMatch c gamma mH mU (complexHeckeFunction φ) (complexHeckeFunction f) := by
  obtain ⟨I, hI⟩ := hm
  let Q := QuasiSplitCentralizer.ofGroup I.group (isQuasiSplit_of_commutative I.group I.reductive)
  intro rU rH oU oH V h₁ h₂
  let IF := fun i : Fin rU.count => ordinaryChartModel c hreg hc I (rU.rep i).2
  let IU := fun i : Fin rH.count => twistedChartModel c hreg hc I (rH.rep i).2
  let hF : ∀ i, Q.action.IsEtaleInnerForm (IF i).group := fun _ =>
    AutomorphicAction.IsEtaleInnerForm.refl Q.action
  let hL : ∀ i, Q.action.IsEtaleInnerForm (IU i).group := fun _ =>
    AutomorphicAction.IsEtaleInnerForm.refl Q.action
  have hsF (i : Fin rU.count) : centralizerSign Q (IF i).group (hF i) = 1 := by
    change (-1 : ℂ) ^ (((splitRank I.group).toNat : ℤ) - (splitRank I.group).toNat) = 1
    rw [sub_self, zpow_zero]
  have hsL (i : Fin rH.count) : centralizerSign Q (IU i).group (hL i) = 1 := by
    change (-1 : ℂ) ^ (((splitRank I.group).toNat : ℤ) - (splitRank I.group).toNat) = 1
    rw [sub_self, zpow_zero]
  have h := (hf gamma hss).2.2 rU rH mU mH inferInstance inferInstance inferInstance
    inferInstance hU hH oU oH V Q IF IU hF hL h₁ h₂
  simpa only [ConjugacyRepresentatives.signedOrbitalIntegral, hsF, hsL, one_mul] using h.2.2.1.symm

end Langlands.Shimura.HarrisClozel
