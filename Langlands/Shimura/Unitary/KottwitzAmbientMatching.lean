import Langlands.Shimura.Unitary.KottwitzChartHaar
import Langlands.Shimura.Unitary.KottwitzExtensionLevel
import Langlands.Shimura.Unitary.KottwitzUnsignedRegularMatching

/-! # Restriction of regular matching to the Kottwitz chart -/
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

open private mapRepresentatives intertwines_symm mem_symm_iff from
  Langlands.Shimura.Unitary.UnitaryChartRegularUnitReduction

namespace Langlands.Shimura.KottwitzLocal.RelativeCM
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

/-- Spherical extensions to the two products with the required stable identity. -/
def MatchingExtensions (f : LevelHecke.LevelHeckeAlgebra ℚ c.level)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup) : Prop :=
  ∃ (g : SchwartzBruhat ((R').J₀ .common)) (ψ : SchwartzBruhat ((R').Jₑ .common))
    (a : SchwartzBruhat (R').P₀) (b : SchwartzBruhat (R').Pₑ),
    g ∘ (e₀) = complexHeckeFunction f ∧ ψ ∘ (eₑ) = complexHeckeFunction φ ∧
    IsChartSphericalExtension ((R').J₀ .common) (R').K₀ g a ∧
    IsChartSphericalExtension ((R').Jₑ .common) (R').Kₑ ψ b ∧
    (R').AmbientMatching .common a b

private theorem volume_map {G₁ H : Type*} [Group G₁] [TopologicalSpace G₁] [MeasurableSpace G₁]
    [BorelSpace G₁] [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : G₁ ≃ₜ* H) {J : Subgroup G₁} {K : Subgroup H} (he : ∀ x, x ∈ J ↔ e x ∈ K)
    {μ : Measure G₁} (hμ : μ (J : Set G₁) = 1) : μ.map e (K : Set H) = 1 := by
  change μ.map e.toHomeomorph.toMeasurableEquiv _ = _
  rw [MeasurableEquiv.map_apply]
  exact (congrArg μ (Set.ext fun x => (he x).symm)).trans hμ

set_option maxHeartbeats 6500000 in
theorem regular_of_matchingExtensions
    (f : LevelHecke.LevelHeckeAlgebra ℚ c.level)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ X.extensionSubgroup)
    (h : MatchingExtensions c hp X f φ) : X.RegularStableMatching f φ := by
  apply UnramifiedExtensionDatum.UnsignedRegularMatching.regular
  obtain ⟨g,ψ,a,b,hg,hψ,ha,hb,hs⟩ := h
  intro γ hγ
  have hsep := separable_chart_of_isRegularSemisimple X.geometric hγ
  have hz := (baseEquivalence_regular c hp X.extension γ).mp hsep
  have hX := ordinary_fibre c hp X γ hγ
  have hY := norm_fibre c hp X γ hγ
  have hu := upperEquivalence_twist c hp X.extension
  obtain ⟨-, -, -, -, -, -, ⟨s⟩, ⟨v⟩⟩ :=
    (chartNormFibreComparison (R') .common).2.2.2 ((e₀) γ) hz
  let Xs : Set G := {x | IsStablyConjugate γ x}
  let Ys : Set X.ExtensionPoints := {x | X.IsNormOf γ x}
  have heX : ∀ x, x ∈ Xs ↔ (e₀) x ∈ (R').ordinaryFibre .common ((e₀) γ) := hX
  have heY : ∀ x, x ∈ Ys ↔ (eₑ) x ∈ (R').normFibre .common ((e₀) γ) := hY
  have he : ∀ x, (e₀) (idG x) = MonoidHom.id _ ((e₀) x) := fun _ => rfl
  have he' : ∀ x, (eₑ) (X.twist x) = (R').chartTwist .common ((eₑ) x) := hu
  refine ⟨⟨mapRepresentatives (e₀).symm (intertwines_symm (e₀) he) (mem_symm_iff (e₀) heX) s⟩,
    ⟨mapRepresentatives (eₑ).symm (intertwines_symm (eₑ) he') (mem_symm_iff (eₑ) heY) v⟩, ?_⟩
  intro rF rU mF mU hmF hmU hrF hrU hK hL oF oU vol hvF hvU
  obtain ⟨M,rfl⟩ := AmbientConjugator.exists_reference c hsep vol
  have := M.isHaarMeasure
  have hK' := volume_map (e₀) (baseEquivalence_level c hp X.extension) hK
  have hL' := volume_map (eₑ) (upperEquivalence_level hp X.extension X.geometric) hL
  have h₀ i := ordinary_transport c hp X hsep M (rF.rep i).val
    ((hX _).mp (rF.rep i).property) _ (hvF i)
  have hₑ i := twisted_transport c hp X hsep M (rU.rep i).val
    ((hY _).mp (rU.rep i).property) _ (hvU i)
  have hmatch := (R').chart_matching .common (e₀) (eₑ) γ hz he'
    (X := Xs) (Y := Ys) heX heY hK' hL' rF rU oF oU M.measure h₀ hₑ ha hb hs
  rw [hg, hψ] at hmatch
  exact hmatch

end Langlands.Shimura.KottwitzLocal.RelativeCM
