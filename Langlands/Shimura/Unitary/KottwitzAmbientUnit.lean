import Langlands.Shimura.Unitary.KottwitzAmbientMatching
import Langlands.BaseChange.Unitary.SimilitudeRegularUnitFundamentalLemmaProof

/-! # Regular unit matching on the common multiplier chart -/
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

open private complexHeckeFunction_one from Langlands.Shimura.Unitary.UnitaryChartRegularUnitReduction
open Langlands.Hecke.TestFunction
namespace Langlands.Shimura.KottwitzLocal.RelativeCM

section Indicator

variable {P G : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The test function of a compact open level. -/
def levelIndicator (K : Subgroup P) (ho : IsOpen (K : Set P)) (hc : IsCompact (K : Set P)) :
    SchwartzBruhat P := subgroupIndicator ⟨K,ho⟩ hc

theorem unit_extension (J K : Subgroup P) (ho : IsOpen (K : Set P)) (hc : IsCompact (K : Set P))
    (e : G ≃ₜ* J) (L : Subgroup G) (hl : IsCompact (L : Set G))
    (he : ∀ t, t ∈ L ↔ (e t).val ∈ K) :
    ∃ f : SchwartzBruhat J, f ∘ e = complexHeckeFunction (J := L) 1 ∧
      IsChartSphericalExtension J K f (levelIndicator K ho hc) := by
  have h₁ : IsOpen (K.subgroupOf J : Set J) := ho.preimage continuous_subtype_val
  have h₂ : IsCompact (K.subgroupOf J : Set J) := by
    have hv : e '' (L : Set G) = (K.subgroupOf J : Set J) := by
      ext y
      obtain ⟨x,rfl⟩ := e.surjective y
      constructor
      · rintro ⟨y,hy,hxy⟩
        obtain rfl := e.injective hxy
        exact (he _).mp hy
      · intro h
        exact ⟨x,(he x).mpr h,rfl⟩
    rw [← hv]
    exact hl.image e.continuous
  have hmem : levelIndicator K ho hc ∈ biInvariant K K := subgroupIndicator_mem ⟨K,ho⟩ hc
  refine ⟨levelIndicator (K.subgroupOf J) h₁ h₂, ?_, hmem, ?_, ?_⟩
  · rw [complexHeckeFunction_one]
    funext x
    change (K.subgroupOf J : Set J).indicator (fun _ => (1 : ℂ)) (e x) = _
    by_cases hx : x ∈ L
    · exact (Set.indicator_of_mem (show e x ∈ K.subgroupOf J from (he x).mp hx) _).trans
        (Set.indicator_of_mem hx (fun _ => (1 : ℂ))).symm
    · exact (Set.indicator_of_notMem (show e x ∉ K.subgroupOf J from mt (he x).mpr hx) _).trans
        (Set.indicator_of_notMem hx _).symm
  · intro x y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
    exact (hmem.2 ⟨b,hb⟩ _).trans (hmem.1 ⟨a,ha⟩ x.val)
  · intro y hy
    have hy' : y ∈ K := by
      by_contra h
      exact hy (Set.indicator_of_notMem h _)
    exact Set.mem_iUnion.mpr ⟨1,DoubleCoset.mem_doubleCoset.mpr ⟨y,hy',1,K.one_mem,by simp⟩⟩

private theorem levelIndicator_pi {I : Type*} [Fintype I] {H : I → Type*}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    (K : ∀ i, Subgroup (H i)) (ho : IsOpen (Subgroup.pi Set.univ K : Set (∀ i, H i)))
    (hc : IsCompact (Subgroup.pi Set.univ K : Set (∀ i, H i)))
    (f : ∀ i, SchwartzBruhat (H i))
    (hf : ∀ i, (f i : H i → ℂ) = (K i : Set (H i)).indicator (fun _ => (1 : ℂ))) :
    levelIndicator (Subgroup.pi Set.univ K) ho hc = SchwartzBruhat.piTensor f := by
  ext x
  rw [SchwartzBruhat.piTensor_apply]
  change (Subgroup.pi Set.univ K : Set (∀ i, H i)).indicator (fun _ => (1 : ℂ)) x = _
  by_cases hx : ∀ i, x i ∈ K i
  · rw [Set.indicator_of_mem (show x ∈ Subgroup.pi Set.univ K from fun i _ => hx i)]
    exact (Finset.prod_eq_one fun i _ => by rw [hf, Set.indicator_of_mem (hx i)]).symm
  · push Not at hx
    obtain ⟨i,hi⟩ := hx
    rw [Set.indicator_of_notMem (show x ∉ Subgroup.pi Set.univ K from fun h => hi (h i trivial))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hf, Set.indicator_of_notMem hi])).symm
end Indicator

open RelativeProduct ChartOrbitalFamily
attribute [local instance] scF scL haarF haarL rightF rightL

section Product

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (R : SimilitudeChartDatum (F₀ := F₀) F n)
  (ρ : ChartMultiplierConstraint)
  [Fintype I] [Nonempty I] [DecidableEq I]

theorem ambient_unit : R.AmbientMatching ρ (levelIndicator R.K₀ R.isOpen_K₀ R.isCompact_K₀)
    (levelIndicator R.Kₑ R.isOpen_Kₑ R.isCompact_Kₑ) := by
  intro z hz q hq r
  let d := R.relative
  refine (congrArg (ordinary r).stableLinear (levelIndicator_pi (fun i => (d i).base.K.subgroup)
    R.isOpen_K₀ R.isCompact_K₀ (fun i => (d i).base.sphericalUnit) (fun _ => rfl))).trans ?_
  refine Eq.trans ?_ (congrArg (twisted r).stableLinear (levelIndicator_pi
    (fun i => (d i).upper.K.subgroup) R.isOpen_Kₑ R.isCompact_Kₑ
    (fun i => (d i).upper.sphericalUnit) (fun _ => rfl))).symm
  refine (product_stableLinear (τ := MonoidHom.id (P₀ d))
    (Y := RelativeProduct.ordinaryFibre d z.val) (fun _ _ => rfl) (fun _ => Iff.rfl)
    (fun _ => continuous_id) (fun i => (r i).ordinary) (fun i => (d i).base.sphericalUnit)).trans ?_
  refine Eq.trans ?_ (product_stableLinear (τ := (action d).toMonoidHom)
    (Y := twistedFibre d z.val) (fun _ _ => rfl) (fun _ => Iff.rfl) (fun i => (d i).continuous_action)
    (fun i => (r i).twisted) (fun i => (d i).upper.sphericalUnit)).symm
  exact Finset.prod_congr rfl fun i _ => (r i).eq_of_matching
    (unramifiedSimilitudeRegularUnitFundamentalLemma (d i))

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

theorem unit_matchingExtensions : MatchingExtensions c hp X 1 1 := by
  obtain ⟨g,hg,ha⟩ := unit_extension ((R').J₀ .common) (R').K₀ (R').isOpen_K₀
    (R').isCompact_K₀ (e₀) c.level X.baseCompact (baseEquivalence_level c hp X.extension)
  obtain ⟨ψ,hψ,hb⟩ := unit_extension ((R').Jₑ .common) (R').Kₑ (R').isOpen_Kₑ
    (R').isCompact_Kₑ (eₑ) X.extensionSubgroup X.extensionCompact
    (upperEquivalence_level hp X.extension X.geometric)
  refine ⟨g,ψ,_,_,hg,hψ,ha,hb,?_⟩
  exact ambient_unit (R') .common

end Langlands.Shimura.KottwitzLocal.RelativeCM
