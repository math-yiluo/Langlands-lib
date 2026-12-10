import Langlands.BaseChange.Unitary.SimilitudeChartGroup
import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Shimura.Unitary.KottwitzRegularCentralizerSign
import Langlands.Shimura.Unitary.KottwitzRegularSphericalFundamentalLemma
import Langlands.Shimura.Unitary.KottwitzSplitChartExtension

/-! # Reduction of the regular Kottwitz chart to relative similitudes -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

universe u v w uU

open NumberField
open Langlands.BaseChange.Unitary Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.KottwitzUnramified
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzLocal

section Coordinates

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {σ : SecondKindInvolution E K A} {n p l : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

/-- Regular semisimplicity in the geometric chart is separability in every
local matrix component. -/
def KottwitzGeometricRegularityComparison
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l)
    (γ : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  IsRegularSemisimple X.geometric γ ↔
    ∀ q : FinitePlacesAbove K (rationalPrimePlace p),
      ((pointUnit c.charts γ).val q).charpoly.Separable

/-- At a regular point, chart stable conjugacy compares the multipliers and
the characteristic polynomial at each CM completion. -/
def KottwitzRegularStableConjugacyComparison
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l)
    (γ x : LocalPoints σ (rationalPrimePlace p)) : Prop :=
  IsRegularSemisimple X.geometric γ →
    (IsStablyConjugate γ x ↔ γ.val.2 = x.val.2 ∧
      ∀ q : FinitePlacesAbove K (rationalPrimePlace p),
        ((pointUnit c.charts γ).val q).charpoly = ((pointUnit c.charts x).val q).charpoly)

local instance : CharZero (BaseField p) :=
  Algebra.charZero_of_charZero ℚ _

local instance : ValuativeRel (BaseField p) :=
  FiniteCompletion.valuativeRel (rationalPrimePlace p)

local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)

local instance (i : FinitePlacesAbove E (rationalPrimePlace p)) :
    CharZero (i.1.adicCompletion E) :=
  Algebra.charZero_of_charZero E _

local instance (i : FinitePlacesAbove E (rationalPrimePlace p)) :
    ValuativeRel (i.1.adicCompletion E) :=
  FiniteCompletion.valuativeRel i.1

local instance (i : FinitePlacesAbove E (rationalPrimePlace p)) :
    IsNonarchimedeanLocalField (i.1.adicCompletion E) :=
  FiniteCompletion.isNonarchimedeanLocalField i.1

/-- In the relative coordinates at the places of `E` over `p`, the Kottwitz
groups, levels, action and regular fibres are those of the common
multiplier chart. -/
def KottwitzCommonMultiplierChartComparison [NeZero n]
    (X : UnramifiedExtensionDatum.{u, v, w, uU} c θ l) : Prop :=
  letI := X.extension.localData.topology
  letI : CharZero X.extension.field.Carrier :=
    Algebra.charZero_of_charZero (Padic p) _
  letI : Algebra ℚ (BaseField p) :=
    IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)
  letI := X.extensionAlgebra
  letI : IsScalarTower ℚ (BaseField p) X.extension.field.Carrier :=
    IsScalarTower.of_algebraMap_eq' X.extension.baseMap.comp_algebraMap.symm
  ∃ (R : SimilitudeChartDatum.{0, uU, v, v, max v uU, max v uU, max u uU, max u uU}
      (F₀ := BaseField p)
      (fun i : FinitePlacesAbove E (rationalPrimePlace p) => i.1.adicCompletion E) n)
    (eL : R.extension.L ≃ₐ[BaseField p] X.extension.field.Carrier)
    (e₀ : LocalPoints σ (rationalPrimePlace p) ≃ₜ* R.J₀ .common)
    (eₑ : X.ExtensionPoints ≃ₜ* R.Jₑ .common)
    (label : (Σ i, (R.relative i).base.unitary.W) ≃ FinitePlacesAbove K (rationalPrimePlace p))
    (coeff : ∀ i j, (R.relative i).base.unitary.B j ≃+* (label ⟨i, j⟩).1.adicCompletion K)
    (coeffₑ : ∀ i, (R.relative i).upper.M ≃+* ∀ j : (R.relative i).base.unitary.W,
      (label ⟨i, j⟩).1.adicCompletion K ⊗[BaseField p] X.extension.field.Carrier),
    R.degree = l ∧
    (∀ s, eL (R.generator s) = X.extension.frobenius (eL s)) ∧
    (∀ i j, placeBelowSplit E (label ⟨i, j⟩) = i ∧
      label ⟨i, (R.relative i).base.unitary.bar j⟩ = placeConj (E := E) _ (label ⟨i, j⟩)) ∧
    (∀ x i j, (pointUnit c.charts x).val (label ⟨i, j⟩) =
      (((R.relative i).base.matrixUnit ((e₀ x).val i)).val j).map (coeff i j)) ∧
    (∀ δ i j, extensionChart c X.extension.field.Carrier δ.val.1.val (label ⟨i, j⟩) =
      ((R.relative i).upper.unitary.matrixCoordinates.symm
        ((R.relative i).upper.matrixUnit ((eₑ δ).val i)).val).map
          ((Pi.evalRingHom _ j).comp (coeffₑ i).toRingHom)) ∧
    (∀ x, R.ν₀ (e₀ x).val = R.scalars₀ x.val.2) ∧
    (∀ δ, R.νₑ (eₑ δ).val = R.scalarsₑ (Units.map eL.symm.toRingHom.toMonoidHom δ.val.2)) ∧
    (∀ x, x ∈ c.level ↔ e₀ x ∈ R.chartLevel₀ .common) ∧
    (∀ δ, δ ∈ X.extensionSubgroup ↔ eₑ δ ∈ R.chartLevelₑ .common) ∧
    (∀ δ, eₑ (X.twist δ) = R.chartTwist .common (eₑ δ)) ∧
    (∀ γ, IsRegularSemisimple X.geometric γ ↔ R.IsRegular (e₀ γ).val) ∧
    ∀ γ, IsRegularSemisimple X.geometric γ →
      (∀ x, IsStablyConjugate γ x ↔ e₀ x ∈ R.ordinaryFibre .common (e₀ γ)) ∧
      (∀ δ, X.IsNormOf γ δ ↔ eₑ δ ∈ R.normFibre .common (e₀ γ))

end Coordinates

/-- Regular spherical and unit base change for the relative groups imply
the corresponding regular statements on the Kottwitz similitude chart.
The regular sign comparison uses `CommutativeCentralizerSignStatement`. -/
def RegularSimilitudeFundamentalLemmaOfCore : Prop :=
  (∀ (F : Type (max u v w uU)) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
      [IsNonarchimedeanLocalField F] (n : ℕ) [NeZero n],
    UnramifiedSimilitudeRegularFundamentalLemma.{max u v w uU, max u v w uU,
      max u v w uU, max u v w uU, max u v w uU, max u v w uU, max u v w uU}
      (F := F) (n := n)) →
  (∀ (F : Type (max u v w uU)) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
      [IsNonarchimedeanLocalField F] (n : ℕ) [NeZero n],
    UnramifiedSimilitudeRegularUnitFundamentalLemma.{max u v w uU, max u v w uU,
      max u v w uU, max u v w uU, max u v w uU, max u v w uU, max u v w uU}
      (F := F) (n := n)) →
  RegularSimilitudeSphericalFundamentalLemma.{u, v, w, uU} ∧
    RegularSimilitudeUnitFundamentalLemma.{u, v, w, uU}

end Langlands.Shimura.KottwitzLocal
