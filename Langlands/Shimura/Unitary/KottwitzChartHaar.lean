import Langlands.Shimura.Unitary.KottwitzAmbientHaar
import Langlands.Shimura.Unitary.KottwitzChartStableTransport
import Langlands.Shimura.Unitary.KottwitzProductFibres
import Langlands.BaseChange.Unitary.SimilitudeChartCentralizerLift

/-! # Associated Haar measures in the common multiplier chart -/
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

open MeasureTheory Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution (changeCoefficients changeCoefficients_id)
set_option linter.unusedSectionVars false
namespace Langlands.Shimura.KottwitzLocal
open KottwitzUnramified

namespace SimilitudeProduct

universe z w
variable {k A I : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}
  {S : I → Type*} [∀ i, CommRing (S i)] [∀ i, TopologicalSpace (S i)]
  {σ : AlgebraInvolution k A} {C : ∀ i, SimilitudeModel.{z,w} (S i) n}
  (P : SimilitudeProduct σ C)

/-- The ambient unit assembled from local conjugators. -/
def conjugator (h : ∀ i, (C i).H) : Aˣ := P.onUnits.symm h

theorem conjugator_spec (h : ∀ i, (C i).H) (x y : σ.similitudes)
    (hh : ∀ i, MulAut.conj (h i) ((C i).matrixUnit (P.components x i)) =
      (C i).matrixUnit (P.components y i)) :
    unitConjugationAlgEquiv (F := k) (P.conjugator h) x.val.1.val = y.val.1.val := by
  change (P.conjugator h * x.val.1 * (P.conjugator h)⁻¹).val = _
  apply congrArg Units.val
  apply P.onUnits.injective
  rw [map_mul, map_mul, map_inv, conjugator, P.onUnits.apply_symm_apply]
  exact funext hh

end SimilitudeProduct
namespace RelativeCM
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
local notation "Fₚ" => BaseField p
local notation "G" => LocalPoints σ P
local notation "Rel" => SimilitudeChartDatum.relative (R')
local notation "idG" => MonoidHom.id G

private local instance (x : G) : BorelSpace (twistedCentralizer idG x) := Subtype.borelSpace _

theorem ordinary_transport {γ : G}
    (hγ : ∀ w, (chartEquiv c.charts γ.val.1.val w).charpoly.Separable)
    (M : ReferenceCentralizerHaar γ) (x : G) (hx : (e₀) x ∈ (R').ordinaryFibre .common ((e₀) γ))
    (ν : Measure (twistedCentralizer idG x)) (hν : M.volume.AssociatedOrdinaryHaar x ν) :
    (R').OrdinaryTransport .common (e₀) γ M.measure x ν := by
  intro h hh
  have hz := (baseEquivalence_regular c hp X.extension γ).mp hγ
  obtain ⟨Ψ,hμ,hΨ⟩ := (R').lift_ordinary .common (e₀) γ hz x hx h hh
  refine ⟨Ψ, Ψ.continuous.measurable, ?_, hΨ⟩
  let B := baseProduct c hp
  have he : IsScalarTower.toAlgHom ℚ Fₚ Fₚ = AlgHom.id ℚ Fₚ := rfl
  let H : AmbientConjugator γ (AlgHom.id ℚ Fₚ) x x := {
    unit := B.conjugator h
    fixed := rfl
    conj := by
      rw [he, changeCoefficients_id]
      exact B.conjugator_spec h γ x hh
    twist := by
      rw [changeCoefficients_id]
      exact congrArg Units.val (show x.val.1 * x.val.1 * x.val.1⁻¹ = x.val.1 by group) }
  have hi : H.Induces Ψ := by
    intro s
    refine ⟨?_, ?_⟩
    · rw [he, changeCoefficients_id]
      exact (B.conjugator_spec h s.val (Ψ s).val (fun i => (hΨ s i).symm)).symm
    · have hinj : Function.Injective B.diagonal :=
        MulEquiv.piUnits.injective.comp (Units.map_injective B.scalar.injective)
      exact congrArg Units.val (show (Ψ s).val.val.2 = s.val.val.2 from hinj (hμ s))
  obtain ⟨hν, -, g, hg, b, hb, ⟨N,hN,hrel⟩, hm⟩ := hν
  exact (H.map_measure c hγ M (baseEmbedding p) rfl Ψ hi ν hν g hg hb hN hrel hm).symm

private theorem conjugate_norm (δ : X.ExtensionPoints) :
    δ * X.twist (X.norm δ) * δ⁻¹ = X.norm δ := by
  have h : X.twist^[l] δ = δ := by
    unfold UnramifiedExtensionDatum.twist
    apply pointsMap_iterate_eq_self
    intro a
    change (⇑X.extension.frobenius)^[l] a = a
    rw [← AlgEquiv.coe_pow, X.extension.cyclic.pow_eq_one]
    rfl
  have hn : δ⁻¹ * X.norm δ * δ = X.twist (X.norm δ) :=
    inv_mul_iteratedNorm_mul X.twist l δ h
  rw [← hn]
  group

private local instance (x : X.ExtensionPoints) : BorelSpace (twistedCentralizer X.twist x) :=
  Subtype.borelSpace _

local notation "τ" => X.extension.frobenius.toAlgHom.restrictScalars ℚ
local notation "ι" => X.extension.embedding.restrictScalars ℚ

private theorem multiplier_extension (s : G) (y : X.ExtensionPoints)
    (hμ : (R').νₑ ((eₑ) y).val = (R').extendScalars ((R').ν₀ ((e₀) s).val)) :
    y.val.2 = (extendPoint X.extension s).val.2 := by
  let B := upperProduct c hp X.extension
  have hinj : Function.Injective B.diagonal := by
    let : Nontrivial (∀ i, (Rel i).extension.L) := by
      obtain ⟨i⟩ : Nonempty (V) := inferInstance
      obtain ⟨j⟩ : Nonempty (Rel i).extension.I := inferInstance
      exact nontrivial_of_ne 1 0 (fun h => one_ne_zero (α := (Rel i).extension.B j)
        (congrFun (congrFun h i) j))
    exact MulEquiv.piUnits.injective.comp (Units.map_injective B.scalar.injective)
  apply hinj
  change (R').νₑ ((eₑ) y).val = (R').νₑ ((eₑ) (extendPoint X.extension s)).val
  rw [hμ]
  funext i
  change _ = (Rel i).upper.multiplier (((eₑ) (extendPoint X.extension s)).val i)
  rw [extension_component]
  rfl

set_option maxHeartbeats 6500000 in
theorem twisted_transport {γ : G}
    (hγ : ∀ w, (chartEquiv c.charts γ.val.1.val w).charpoly.Separable)
    (M : ReferenceCentralizerHaar γ) (x : X.ExtensionPoints)
    (hx : (eₑ) x ∈ (R').normFibre .common ((e₀) γ))
    (ν : Measure (twistedCentralizer X.twist x)) (hν : M.volume.AssociatedExtensionHaar X x ν) :
    (R').TwistedTransport .common (e₀) (eₑ) γ X.twist M.measure x ν := by
  intro h hh
  have hz := (baseEquivalence_regular c hp X.extension γ).mp hγ
  obtain ⟨Ψ,hμ,hΨ⟩ := (R').lift_twisted .common (e₀) (eₑ) γ X.twist
    (upperEquivalence_twist c hp X.extension) hz x hx h hh
  refine ⟨Ψ, Ψ.continuous.measurable, ?_, hΨ⟩
  let B := upperProduct c hp X.extension
  have hc : ∀ i, MulAut.conj (h i) ((Rel i).upper.matrixUnit
      (((eₑ) (extendPoint X.extension γ)).val i)) =
      (Rel i).upper.matrixUnit (((eₑ) (X.norm x)).val i) := by
    intro i
    rw [extension_component, norm_component]
    exact hh i
  let H : AmbientConjugator γ (τ) x (X.norm x) := {
    unit := B.conjugator h
    fixed := AlgHom.ext fun s => X.extension.frobenius.commutes (baseFieldEquiv p s)
    conj := B.conjugator_spec h (extendPoint X.extension γ) (X.norm x) hc
    twist := congrArg (fun z : X.ExtensionPoints => z.val.1.val) (conjugate_norm c X x) }
  have hi : H.Induces Ψ := by
    intro s
    refine ⟨?_, ?_⟩
    · have he (i) : MulAut.conj (h i) ((Rel i).upper.matrixUnit
          (((eₑ) (extendPoint X.extension s.val)).val i)) =
          (Rel i).upper.matrixUnit (((eₑ) (Ψ s).val).val i) := by
        rw [extension_component]
        exact (hΨ s i).symm
      exact (B.conjugator_spec h (extendPoint X.extension s.val) (Ψ s).val he).symm
    · exact congrArg Units.val (multiplier_extension c hp X s.val (Ψ s).val (hμ s))
  obtain ⟨hν, -, g, hg, b, hb, ⟨N,hN,hrel⟩, hm⟩ := hν
  have he : (ι).comp X.extension.baseMap = baseEmbedding p :=
    AlgHom.ext fun s => X.extension.embedding.commutes (baseFieldEquiv p s)
  exact (H.map_measure c hγ M (ι) he Ψ hi ν hν g hg hb hN hrel hm).symm

end RelativeCM
end Langlands.Shimura.KottwitzLocal
