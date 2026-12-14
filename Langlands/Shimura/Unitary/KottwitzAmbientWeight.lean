import Langlands.Shimura.Unitary.KottwitzAmbientMatching
import Langlands.Shimura.Unitary.UnitaryChartSatakeSum
import Langlands.BaseChange.Unitary.SimilitudeChartSatakeComparisonProof

/-! # Weighted Hecke sums for the common multiplier comparison -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped WithZero

open MeasureTheory Langlands.TraceFormula Langlands.HarmonicAnalysis
open Langlands.Shimura.UnitaryFundamentalLemma
set_option linter.unusedSectionVars false
attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace
namespace Langlands.Shimura.KottwitzLocal.RelativeCM
open RelativeProduct Langlands.Hecke.TestFunction
attribute [local instance] scF scL haarF haarL
section Product
variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (R : SimilitudeChartDatum (F₀ := F₀) F n)
  (ρ : ChartMultiplierConstraint)
  [Fintype I] [Nonempty I] [DecidableEq I]
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {U : Subgroup G} {V : Subgroup H} (j : G ≃ₜ* R.J₀ ρ) (u : H ≃ₜ* R.Jₑ ρ)
    (f : LevelHecke.LevelHeckeAlgebra ℚ U) (φ : LevelHecke.LevelHeckeAlgebra ℚ V)

local notation "D" => R.relative

/-- The two sums of Hecke coefficients against normalized Iwasawa weights. -/
def WeightedIdentity : Prop :=
  ∀ χ : ∀ i, (D i).base.UnramifiedCharacter,
    (∑ q ∈ f.1.support, (f.1 q : ℂ) * productWeight (fun i => (D i).base) χ (j q.out).val) =
      ∑ q ∈ φ.1.support, (φ.1 q : ℂ) * productWeight (fun i => (D i).upper)
        (fun i => (D i).normCharacter (χ i)) (u q.out).val

theorem ambient_of_weighted
    (core : ∀ i g ψ, IsNormPair (D i) g ψ → RegularStableMatching (D i) g ψ)
    (hj : ∀ x, x ∈ U ↔ (j x).val ∈ R.K₀) (hu : ∀ y, y ∈ V ↔ (u y).val ∈ R.Kₑ)
    (hs : WeightedIdentity R ρ j u f φ) :
    ∃ (a : ChartLift j R.K₀ f) (b : ChartLift u R.Kₑ φ), R.AmbientMatching ρ a.ambient b.ambient := by
  obtain ⟨a⟩ := nonempty_chartLift j hj f (R.isClosed_J₀ ρ) R.isOpen_K₀ R.isCompact_K₀
    (R.ambientDoubleCosetRestricts₀ ρ)
  obtain ⟨b⟩ := nonempty_chartLift u hu φ (R.isClosed_Jₑ ρ) R.isOpen_Kₑ R.isCompact_Kₑ
    (R.ambientDoubleCosetRestrictsₑ ρ)
  obtain ⟨m, A, ha⟩ := sphericalTensorExpansion (fun i => (D i).base.K.subgroup) a.ambient a.extension.spherical
  obtain ⟨k, B, hb⟩ := sphericalTensorExpansion (fun i => (D i).upper.K.subgroup) b.ambient b.extension.spherical
  refine ⟨a,b,?_⟩
  rw [ha,hb]
  intro z hz q hq r
  refine RelativeProduct.matching r core A B ?_
  intro χ
  have h2 (i) : IsUnit (2 : F i) := IsUnit.mk0 _ two_ne_zero
  have h2' (i) : IsUnit (2 : (D i).extension.L) := by
    have h := (h2 i).map (algebraMap (F i) (D i).extension.L)
    rwa [map_ofNat] at h
  have : (R.J₀ ρ).Normal := by unfold SimilitudeChartDatum.J₀; infer_instance
  have : (R.Jₑ ρ).Normal := by unfold SimilitudeChartDatum.Jₑ; infer_instance
  let χ' := fun i => (D i).normCharacter (χ i)
  refine (productWeight_integral (fun i => (D i).base) χ h2 A _ ha).symm.trans ?_
  refine Eq.trans ?_ (productWeight_integral (fun i => (D i).upper) χ' h2' B _ hb)
  exact (a.integral_mul_weight hj R.isOpen_K₀ (volume_K₀ D) _ (productWeight_right _ χ)).trans
    ((hs χ).trans (b.integral_mul_weight hu R.isOpen_Kₑ (volume_Kₑ D) _ (productWeight_right _ χ')).symm)

end Product

open KottwitzUnramified KottwitzDual
attribute [local instance] splitGeometricBaseAlgebra FrobeniusExtension.scalarAlgebra

universe u v t
variable {E : Type u} {K : Type v} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] {p l : ℕ} [Fact p.Prime]

local notation "P" => rationalPrimePlace p
local notation "V" => FinitePlacesAbove E P
local notation "W" => fun i : V => FinitePlacesAbove K (Subtype.val i)
local notation "Ev" => fun i : V => adicCompletion E (Subtype.val i)

attribute [local instance] cmCharZero cmValRel cmLocal
private local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
private local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
private local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
private local instance (G : PadicField.{t} p) : CharZero G.Carrier := Algebra.charZero_of_charZero (Padic p) _
private local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

attribute [local instance] liesOverPrime fibreTower
local notation "ChartPlaces" => FinitePlacesAbove K P
universe a
variable {A : Type a} [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {σ : SecondKindInvolution E K A} {n : ℕ} [NeZero n]
    (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) (D : FrobeniusExtension.{t} p l)

local notation "R" => chart E n hp D
local notation "L" => D.scalarCoordinates.L
local notation "U" => D.field.Carrier
private local instance scalarTower : IsScalarTower ℚ (BaseField p) (U) :=
  IsScalarTower.of_algebraMap_eq' D.baseMap.comp_algebraMap.symm

attribute [local instance] completionModule FrobeniusExtension.upperScalarModule
  FrobeniusExtension.tensorReduced' FrobeniusExtension.tensorArtinian'

private local instance extensionTopology : TopologicalSpace (U) := D.localData.topology
private local instance extensionValuation : ValuativeRel (U) := D.localData.valuativeRel
private local instance extensionLocal : IsNonarchimedeanLocalField (U) := D.localData.localField

variable [Module.Finite ℚ A]
variable [IsScalarTower E K A] {θ : ℂ →+* PadicAlgCl p}
  (X : UnramifiedExtensionDatum.{u,v,a,t} c θ l)

local notation "D'" => X.extension
local notation "R'" => chart E n hp X.extension
local notation "e₀" => baseEquivalence c hp X.extension
local notation "eₑ" => upperEquivalence c hp X.extension
local notation "G" => LocalPoints σ P
local notation "idG" => MonoidHom.id G
open scoped Classical

theorem matchingExtensions_of_weighted
    (core : ∀ i g ψ, IsNormPair ((R').relative i) g ψ → RegularStableMatching ((R').relative i) g ψ)
    (f : LevelHecke.LevelHeckeAlgebra ℚ c.level)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup)
    (hs : WeightedIdentity (R') .common (e₀) (eₑ) f φ) : MatchingExtensions c hp X f φ := by
  obtain ⟨a,b,h⟩ := ambient_of_weighted (R') .common (e₀) (eₑ) f φ core
    (baseEquivalence_level c hp X.extension) (upperEquivalence_level hp X.extension X.geometric) hs
  exact ⟨a.test,b.test,a.ambient,b.ambient,a.onChart,b.onChart,a.extension,b.extension,h⟩

end Langlands.Shimura.KottwitzLocal.RelativeCM
