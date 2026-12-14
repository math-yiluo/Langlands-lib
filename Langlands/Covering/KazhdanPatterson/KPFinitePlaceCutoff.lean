import Langlands.Covering.KazhdanPatterson.KPRegularInterpolation
import Langlands.Covering.KazhdanPatterson.KPIsotypicCharacter
import Langlands.Covering.KazhdanPatterson.KPLinearLiftCharacter

/-! # Regular approximation of the two finite-place coefficient distributions -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology HarmonicAnalysis HarmonicAnalysis.Distribution
open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

/-- A possibly absent irreducible admissible character in a trace coefficient. -/
def KPCharacterOrZero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure] (T : Distribution G) : Prop :=
  T = 0 ∨ ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (τ : Representation ℂ G W)
    (ht : IsAdmissible τ), τ.IsIrreducible ∧ T = Character.distribution μ τ ht

section Covered
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension} [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

theorem kpIsotypicCharacter_or_zero {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hν : IsKPQuotientRightInvariant D σ ν) (j : G →* D.cocycle.Extension)
    (X : Submodule ℂ (Lp ℂ 2 ν)) : KPCharacterOrZero μ (kpIsotypicCharacter μ hν j X) := by
  by_cases h : kpIsotypicCharacter μ hν j X = 0
  · exact Or.inl h
  obtain ⟨W, _, _, τ, ht, hiso, hir⟩ := exists_isotypic_of_character_ne_zero μ h
  exact Or.inr ⟨W, _, _, τ, ht, hir, kpIsotypicCharacter_eq μ ht hiso hir⟩

end Covered

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
  {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {v : HeightOneSpectrum (𝓞 K)}

open HarmonicAnalysis Classical
open NormalizedTwoCocycle.Extension (projection)

set_option hygiene false in
local notation "L" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c hc ρ
set_option hygiene false in
local notation "G" => (T).Extension


theorem kpLinearLiftCharacter_or_zero (e : FiniteCompletion K v ≃+* L) (hε : Function.Injective ε)
    (D : LocalSplitData (projection T)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (C : CuspidalOperatorRealization.IsoClass K r),
      KPCharacterOrZero μ (kpLinearLiftCharacter e hε D μ C) := by
  intro μ _ C
  unfold kpLinearLiftCharacter
  split
  · rename_i h
    obtain ⟨_, _, U, _, _, _, _, _, τ, ht, _, _, hl, he⟩ := h.choose_spec
    exact Or.inr ⟨U, _, _, τ, ht, hl.1, he⟩
  · exact Or.inl rfl

variable (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
    (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)

omit [CompactSpace (AdeleQuotient K)] in
include hcoeff in
theorem KPCharacterOrZero.tendsto (D : LocalSplitData (projection T)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (χ : Distribution G), KPCharacterOrZero μ χ →
      ∀ f : SchwartzBruhat G,
        Tendsto (fun m => χ (kpRegularTraceCutoff T D m f)) atTop (𝓝 (χ f)) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro μ hμ χ hχ f
  rcases hχ with rfl | ⟨W, _, _, τ, ht, hir, rfl⟩
  · exact tendsto_const_nhds
  have key := kpRegularTraceCutoff_character
    (hn := kpFinitePlace_natCast_ne_zero v) (hA := kpFinitePlace_rootsOfUnity_pow v)
    (H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (hc := hc (.inl v))
    (ψ := kpFinitePlaceKernelCharacter hζ v ρ) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (.inr rfl) (Nat.succ_pos r) (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
    D τ ht hir
  exact @key μ hμ f

omit [CompactSpace (AdeleQuotient K)] in
include hcoeff in
/-- A single regular test suffices when only finitely many distinct characters occur,
regardless of the number of indices. -/
theorem kpFinitePlace_regularReplacement {ι : Type*} (D : LocalSplitData (projection T)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (χ : ι → Distribution G),
      (∀ i, KPCharacterOrZero μ (χ i)) → (Set.range χ).Finite →
      ∀ (η : rootsOfUnity n L →* ℂˣ) (f : SchwartzBruhat G),
        IsAntiGenuine (NormalizedTwoCocycle.Extension.inl T) η f →
        ∃ g ∈ kpRegularTestSpace T D η, ∀ i, χ i g = χ i f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro μ hμ χ hχ hfin η f hf
  have := hfin.to_subtype
  have ht (x : Set.range χ) : Tendsto (fun m => x.val (kpRegularTraceCutoff T D m f))
      atTop (𝓝 (x.val f)) := by
    obtain ⟨i, hi⟩ := x.property
    rw [← hi]
    exact @KPCharacterOrZero.tendsto K _ _ r n _ hζ c hc ρ v hcoeff D μ hμ _ (hχ i) f
  obtain ⟨g, hg, he⟩ := kpRegularInterpolation T D η (fun x : Set.range χ => x.val) f hf ht
  exact ⟨g, hg, fun i => he ⟨χ i, i, rfl⟩⟩

end Langlands.KazhdanPatterson
