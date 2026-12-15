import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorNonzero
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCoverProduct
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Full products with one local factor replaced -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter _root_.Topology Global QuotientIntegration HarmonicAnalysis Hecke Hecke.HeckeAlgebra
open NormalizedTwoCocycle.Extension (projection inl)
open scoped RestrictedProduct Classical
attribute [local instance] trivialCoefficientAction

/-- A local central average of a smooth compact test is a full test. -/
theorem isKPFullTest_centerAverage {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    (α : Measure (Subgroup.center G)) [α.IsMulRightInvariant]
    (ω : Subgroup.center G →* ℂˣ) (a : SchwartzBruhat G) : IsKPFullTest ω (centerAverage α ω a) := by
  refine ⟨?_,centerAverage_mul α ω a,tsupport a,a.hasCompactSupport,?_⟩
  · obtain ⟨J,_,_,hj⟩ := TestFunction.commonCompactOpenBiInvariance G {a} ⊤
    have hr := (hj a (Finset.mem_singleton_self a)).2
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_const (y := centerAverage α ω a x)).congr
    have he : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ J :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (J.isOpen.mem_nhds (show x⁻¹ * x ∈ J by simp))
    filter_upwards [he] with y hy
    unfold centerAverage
    apply integral_congr_ae
    filter_upwards with z
    rw [← hr ⟨_,hy⟩ (z.val * x)]
    simp only [mul_assoc, mul_inv_cancel_left]
  · intro g hg
    by_contra! hn
    apply hg
    unfold centerAverage
    exact integral_eq_zero_of_ae (Eventually.of_forall fun z => by
      have hz : a (z.val * g) = 0 := by
        by_contra h
        exact hn z⁻¹ _ (subset_tsupport a h) (by simp)
      simp [hz,zero_mul])

section Restricted
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H}
  [MeasurableSpace H]
  {Γ : Subgroup H} {t : KPTraceCentralTest Γ} {f : ∀ i, G i → ℂ}
  {ω : ∀ i, Subgroup.center (G i) →* ℂˣ}

/-- Every restricted tuple with these local characters admits a central
representative compatible with the reference test. -/
def HasKPFullProducts (p : (Πʳ i, [G i, K i]) →* H) (t : KPTraceCentralTest Γ)
    (ω : ∀ i, Subgroup.center (G i) →* ℂˣ) : Prop :=
  ∀ f, IsKPRestrictedTest K ω f → HasKPFullProduct p t f

theorem HasKPFullProducts.replace (h : HasKPFullProducts p t ω) (hf : IsKPRestrictedTest K ω f)
    (i : ι) (a : G i → ℂ) (ha : IsKPFullTest (ω i) a) :
    ∃ f', (∀ k, k ≠ i → f k = f' k) ∧ f' i = a ∧ HasKPFullProduct p t f' := by
  refine ⟨Function.update f i a,fun k hk => (Function.update_of_ne hk _ _).symm,
    Function.update_self ..,h _ ⟨?_,?_⟩⟩
  · intro k
    by_cases he : k = i
    · subst k
      rw [Function.update_self]
      exact ha
    rw [Function.update_of_ne he]
    exact hf.full k
  · filter_upwards [hf.level, eventually_cofinite_ne i] with k hk he
    rwa [Function.update_of_ne he]

end Restricted

section Cover

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : r ≠ 0)

local notation "I" => KTheory.NumberFieldPlace K
local notation "Y" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "Z" => Subgroup.center D.cocycle.Extension
variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  [Finite A] (hA : ∀ a : A, a ^ n = 1)

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

include hσ hr hOpen hπ hA in
/-- All restricted tuples for the restrictions of the given genuine adelic
central character admit full products with the reference central data. -/
theorem kpTraceCover_fullProducts (ε : FaithfulCoefficientCharacter A)
    (η : Z →* ℂˣ) (ht : ∀ z : Z, z.val ∈ kpAutomorphicSubgroup D σ → η z = 1)
    (he : ∀ a, η ⟨inl D.cocycle a, D.cocycle.inl_mem_center a⟩ = ε.val a)
    (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)
    (hn : ν ≠ 0) [IsFiniteMeasure ν] (hη : Continuous η)
    [IsTopologicalGroup Y] [SecondCountableTopology Y] [T2Space Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (t : KPTraceCentralTest Γ) [t.μ.IsHaarMeasure]
    (hw : ∀ (z : Z) (y : Subgroup.center Y), q z.val = y.val → t.ω y = η z) :
    HasKPFullProducts ((q).comp D.coverMap) t (kpTraceCoverRestriction D η) := by
  intro f hf
  obtain ⟨s,hm,hs,_,hp,_⟩ := exists_kpTraceCoverProduct D σ hσ hr hOpen hπ hA ε η ht he ν hν hn hf hη t.μ
  refine ⟨s,?_,hm.symm,hp⟩
  ext y
  obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) y.val
  have hc := (kpTraceSplit_center_iff D hr hOpen hπ hA z).mp (hz.symm ▸ y.property)
  rw [hw ⟨z,hc⟩ y hz,hs ⟨z,hc⟩ y hz]

end Cover

section Sector
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "H" => Lp ℂ 2 ν
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Hecke.HeckeAlgebra
open Langlands.TraceFormula.RestrictedTensor
open scoped Classical
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)
local notation "p" => (q).comp D.coverMap
variable {C : Set (Submodule ℂ (Lp ℂ 2 ν))}
  [Finite A] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hr : r ≠ 0) (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (hA : ∀ a : A, a ^ n = 1)
variable [IsTopologicalGroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [T2Space (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [LocallyCompactSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [SecondCountableTopology (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [MeasurableSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [BorelSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  {Γ : Subgroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {t : KPTraceCentralTest Γ} {dg : Measure (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {F : ∀ i, (D.localCocycle i).Extension → ℂ}

variable [IsFiniteMeasure ν] [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf
    (Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {w : C → ℂ}

include hr hOpen hπ hA hσ

set_option maxHeartbeats 2000000 in
/-- Nonvanishing on any smooth compact test giving the specified factor by
central averaging, for a restricted tuple admitting all full products. -/
theorem HasKPSectorWeights.nonzero_of_restricted (hw : HasKPSectorWeights hν C t dg F w)
    {ω : ∀ i, Subgroup.center (L i) →* ℂˣ} (hp : HasKPFullProducts p t ω)
    (hf : IsKPRestrictedTest D.liftedLevel ω F)
    (j : C) (hj : w j ≠ 0) (i : V) [T2Space (L i)] [LocallyCompactSpace (L i)]
    [SecondCountableTopology (L i)] [TotallyDisconnectedSpace (L i)] [MeasurableSpace (L i)]
    [BorelSpace (L i)] (μ : Measure (L i)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (α : Measure (Subgroup.center (L i))) [IsFiniteMeasureOnCompacts α] [α.IsMulRightInvariant]
    (hω : Continuous (ω i)) (a : SchwartzBruhat (L i))
    {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ (L i) U} (hρ : IsAdmissible ρ)
    (hi : ρ.IsIrreducible) (his : IsKPL2RightTranslationIsotypic ν hν ρ (D.localEmbedding i) j.val)
    (ha : F i = centerAverage α (ω i) a) : Character.distribution μ ρ hρ a ≠ 0 := by
  obtain ⟨J,_,hJ,hb⟩ := TestFunction.commonCompactOpenBiInvariance (L i) {a} ⊤
  let b : Corner μ J hJ := ⟨(toTestFunction μ).symm a,hb a (Finset.mem_singleton_self a)⟩
  obtain ⟨F',hoff,h0,hprod⟩ := hp.replace hf i (kpFullLevel μ α (ω i) J hJ)
    (isKPFullTest_centerAverage α (ω i) (normalizedIndicator μ J hJ))
  exact hw.nonzero hr hOpen hπ hA hσ j hj i μ α (ω i) hω J hJ b hρ hi his hoff h0 ha hprod

end Sector
end Langlands.KazhdanPatterson
