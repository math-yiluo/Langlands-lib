import Langlands.Covering.KazhdanPatterson.KPFixedCentreFreeTest
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticTransfer
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFullProducts
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTwistedConvolution

/-! # Elliptic character values detected by nonzero weights -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open GeneralLinear JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open HarmonicAnalysis _root_.MeasureTheory
attribute [local instance] trivialCoefficientAction

section Local

/-- Character nonvanishing over a regular elliptic power, in the normalized
star section of the twisted cover. -/
def HasKPEllipticStarValue {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n] (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    [TopologicalSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
    [IsTopologicalGroup (κ.pointwiseMul (determinantTwist H c)).Extension]
    [T2Space (κ.pointwiseMul (determinantTwist H c)).Extension]
    [LocallyCompactSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
    [TotallyDisconnectedSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (κ.pointwiseMul (determinantTwist H c)).Extension V)
    (ha : IsAdmissible ρ) : Prop :=
  ∃ y : GeneralLinear r F, IsRegularElliptic (y ^ n) ∧ ∃ a : ℂ, a ≠ 0 ∧
    HasCharacterValue ρ ha (kpTwistedStarMap hn κ H c y) a

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]

set_option maxHeartbeats 2400000 in
/-- A nonzero trace on a test supported over elliptic powers detects a nonzero star value. -/
theorem hasKPEllipticStarValue_of_trace
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace (σ).Extension := borel _
    haveI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V)
      (ha : IsAdmissible ρ), ρ.IsIrreducible →
      (∀ a v, ρ (inl σ a) v = (ε.val a : ℂ) • v) →
      ∀ f : SchwartzBruhat σ.Extension, Function.support f ⊆ kpEllipticPowerLocus σ →
        Character.distribution μ ρ ha f ≠ 0 → HasKPEllipticStarValue hn κ H c ρ ha := by
  intro κ σ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro μ _ ε V _ _ ρ ha hi hg f hf hne
  obtain ⟨θ,hθ,hval,_⟩ := kpCharacterLocalIntegrability F n hζ hn hA H hH r hr c hc ψ hψ D V ρ ha hi
  obtain ⟨x,hx,hx'⟩ : ∃ x, f x ≠ 0 ∧ θ x ≠ 0 := by
    by_contra! h
    apply hne
    rw [(hθ μ).2 f]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hfx : f x = 0
    · simp [hfx]
    simp [h x hfx]
  obtain ⟨hell,y,hy⟩ := hf hx
  have hy' : IsRegularElliptic (y ^ n) := hy ▸ hell
  let s := kpTwistedStarMap hn κ H c y
  have hs : projection σ s = y ^ n := projection_kpTwistedStarMap hn κ H c y
  have hv := hval s (hs.symm ▸ hy'.1)
  refine ⟨y,hy',θ s,?_,hv⟩
  have hk : x * s⁻¹ ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hy, hs, mul_inv_cancel]
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
  obtain ⟨a,he⟩ := hk
  have he' := hasCharacterValue_mul_left_of_scalar hv (hg a)
  rw [he, inv_mul_cancel_right] at he'
  intro hz
  exact hx' ((hval x hell.1).unique he' |>.trans (by rw [hz,mul_zero]))

end Local
open Filter Global QuotientIntegration Hecke
open scoped Classical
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
/-- Test the local trace in isomorphic coordinates, with the local test
pulled back before central averaging in restricted product coordinates. -/
theorem HasKPSectorWeights.nonzero_twisted (hw : HasKPSectorWeights hν C t dg F w)
    {ω : ∀ i, Subgroup.center (L i) →* ℂˣ} (hp : HasKPFullProducts p t ω)
    (hf : IsKPRestrictedTest D.liftedLevel ω F)
    (j : C) (hj : w j ≠ 0) (i : V) [MeasurableSpace (L i)] [BorelSpace (L i)]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (e : L i ≃ₜ* G) (ι : G →* D.cocycle.Extension)
    (he : ∀ x, ι x = D.localEmbedding i (e.symm x))
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (α : Measure (Subgroup.center (L i))) [IsFiniteMeasureOnCompacts α] [α.IsMulRightInvariant]
    (hω : Continuous (ω i)) (a : SchwartzBruhat G)
    {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G U} (hρ : IsAdmissible ρ)
    (hi : ρ.IsIrreducible) (his : IsKPL2RightTranslationIsotypic ν hν ρ ι j.val)
    (ha : F i = centerAverage α (ω i) (TestFunction.pullback e.toHomeomorph a)) :
    Character.distribution μ ρ hρ a ≠ 0 := by
  have : T2Space (L i) := e.toHomeomorph.isEmbedding.t2Space
  have : LocallyCompactSpace (L i) := e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology (L i) := e.toHomeomorph.isEmbedding.secondCountableTopology
  have : TotallyDisconnectedSpace (L i) := e.toHomeomorph.symm.totallyDisconnectedSpace
  let η := μ.map e.symm
  have : η.IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have : η.IsMulRightInvariant := isMulRightInvariant_map e.symm μ
  have hp' : MeasurePreserving e η μ := by
    refine ⟨e.continuous.measurable, ?_⟩
    unfold η
    rw [Measure.map_map (show Measurable e from e.continuous.measurable)
      (show Measurable e.symm from e.symm.continuous.measurable),
      show (e ∘ e.symm) = id from funext e.apply_symm_apply, Measure.map_id]
  have hpull := isAdmissible_comp_continuousMulEquiv ρ e hρ
  rw [← Character.distribution_pullback e η μ hp' ρ hρ hpull a]
  exact hw.nonzero_of_restricted hr hOpen hπ hA hσ hp hf j hj i η α hω _ hpull
    ((isIrreducible_comp_continuousMulEquiv_iff ρ e).mpr hi)
    (his.comp_group e.toMonoidHom _ (fun x => (he (e x)).trans
      (congrArg (D.localEmbedding i) (e.symm_apply_apply x)))) ha

end Sector
end Langlands.KazhdanPatterson
