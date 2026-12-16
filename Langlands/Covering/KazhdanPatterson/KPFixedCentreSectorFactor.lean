import Langlands.Covering.KazhdanPatterson.KPFixedCentreFullProducts
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePatchRecovery

/-! # Local character factors in fixed central sectors -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter _root_.Topology Global QuotientIntegration HarmonicAnalysis Hecke Hecke.HeckeAlgebra
open NormalizedTwoCocycle.Extension (projection inl)
open scoped RestrictedProduct Classical
attribute [local instance] trivialCoefficientAction
section Restricted
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H}
  [MeasurableSpace H]
  {Γ : Subgroup H} {t : KPTraceCentralTest Γ} {f : ∀ i, G i → ℂ}
  {ω : ∀ i, Subgroup.center (G i) →* ℂˣ}
  [IsTopologicalGroup H] [SecondCountableTopology H] [BorelSpace H]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Changing a restricted family at finitely many places to full local
averages preserves restrictedness and gives bounded operators. -/
theorem HasKPFullProducts.boundedPatches (h : HasKPFullProducts p t ω) (hf : IsKPRestrictedTest K ω f)
    (R : H →* (E →L[ℂ] E)) (hn : ∀ g y, ‖R g y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => R g y)
    (dg : Measure H) [dg.IsHaarMeasure] (Y : Finset ι)
    [∀ i : Y, IsTopologicalGroup (G i.val)] [∀ i : Y, T2Space (G i.val)]
    [∀ i : Y, LocallyCompactSpace (G i.val)] [∀ i : Y, TotallyDisconnectedSpace (G i.val)]
    [∀ i : Y, MeasurableSpace (G i.val)] [∀ i : Y, BorelSpace (G i.val)]
    (α : ∀ i : Y, Measure (Subgroup.center (G i.val))) [∀ i, (α i).IsMulRightInvariant] :
    HasKPBoundedPatches p t R dg f Y α (fun i => ω i.val) := by
  intro a
  refine (h _ ⟨?_, ?_⟩).bounded R hn hc dg
  · intro k
    by_cases hk : k ∈ Y
    · rw [kpTestPatch, dite_eq_left hk]
      exact isKPFullTest_centerAverage (G := G (⟨k,hk⟩ : Y).val) (α ⟨k,hk⟩) (ω k) (a ⟨k,hk⟩)
    rw [kpTestPatch, dite_eq_right hk]
    exact hf.full k
  · filter_upwards [hf.level, Y.finite_toSet.compl_mem_cofinite] with k hk he
    rwa [kpTestPatch, dite_eq_right (show k ∉ Y from he)]

end Restricted

open private fullProduct_separate from Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorNonzero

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

/-- On a fixed summand all existing patched weights are products of local
character distributions with one common scalar. -/
def HasKPSectorFactor (hν : IsKPQuotientRightInvariant D σ ν) (C : Set (Submodule ℂ H))
    (t : KPTraceCentralTest Γ) (dg : Measure M) (F : ∀ i, (D.localCocycle i).Extension → ℂ)
    (j : C) (Y : Finset V) [∀ i : Y, MeasurableSpace (L i.val)]
    [∀ i : Y, BorelSpace (L i.val)] [∀ i : Y, T2Space (L i.val)]
    [∀ i : Y, LocallyCompactSpace (L i.val)] [∀ i : Y, TotallyDisconnectedSpace (L i.val)]
    (α : ∀ i : Y, Measure (Subgroup.center (L i.val)))
    (ω : ∀ i, Subgroup.center (L i) →* ℂˣ) (μ : ∀ i : Y, Measure (L i.val))
    [∀ i, (μ i).IsHaarMeasure]
    {U : Y → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (ρ : ∀ i : Y, Representation ℂ (L i.val) (U i)) (hρ : ∀ i, IsAdmissible (ρ i)) (c : ℂ) : Prop :=
  ∀ (a : ∀ i : Y, SchwartzBruhat (L i.val)) (w : C → ℂ),
    HasKPSectorWeights hν C t dg (kpTestPatch Y F (fun i => centerAverage (α i) (ω i.val) (a i))) w →
    w j = (∏ i : Y, Character.distribution (μ i) (ρ i) (hρ i) (a i)) * c

include hr hOpen hπ hA hσ

set_option maxHeartbeats 2000000 in
/-- An isotypic summand admits a uniform scalar without assuming trace
class of all the local replacements on the whole sector. -/
theorem HasKPSectorWeights.exists_factor (hw : HasKPSectorWeights hν C t dg F w)
    {ω : ∀ i, Subgroup.center (L i) →* ℂˣ} (hp : HasKPFullProducts p t ω)
    (hf : IsKPRestrictedTest D.liftedLevel ω F) (j : C) (Y : Finset V)
    [∀ i : Y, T2Space (L i.val)] [∀ i : Y, LocallyCompactSpace (L i.val)]
    [∀ i : Y, SecondCountableTopology (L i.val)] [∀ i : Y, TotallyDisconnectedSpace (L i.val)]
    [∀ i : Y, MeasurableSpace (L i.val)] [∀ i : Y, BorelSpace (L i.val)]
    (μ : ∀ i : Y, Measure (L i.val)) [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    (α : ∀ i : Y, Measure (Subgroup.center (L i.val))) [∀ i, IsFiniteMeasureOnCompacts (α i)]
    [∀ i, (α i).IsMulRightInvariant] (hω : ∀ i : Y, Continuous (ω i.val))
    {U : Y → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (ρ : ∀ i : Y, Representation ℂ (L i.val) (U i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (hi : ∀ i, (ρ i).IsIrreducible)
    (his : ∀ i, IsKPL2RightTranslationIsotypic ν hν (ρ i) (D.localEmbedding i.val) j.val) :
    ∃ c, HasKPSectorFactor hν C t dg F j Y α ω μ ρ hρ c := by
  obtain ⟨hx,hz,_⟩ := hw j
  let : CompleteSpace j.val := hx.1.completeSpace_coe
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous
  let R := kpSummandQuotientAction D ν hν j.val hx
  have hn : ∀ g x, ‖R g x‖ = ‖x‖ := by
    intro g x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) g
    exact (kpL2RightTranslate ν hν g).norm_map x.val
  have hc : ∀ x, Continuous fun g => R g x := by
    intro x
    apply (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr
    exact (continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).subtype_mk _
  have hΓ : ∀ z : Subgroup.center M, z.val ∈ Γ → ∀ x, R z.val x = x := by
    intro z hzg x
    unfold R
    rw [hz,t.trivial z hzg,Units.val_one,one_smul]
  have hb := hp.boundedPatches hf R hn hc dg Y α
  obtain ⟨c,hc'⟩ := hb.exists_scalar (G := fun i => L i) (K := D.liftedLevel)
    («p» := p) (t := t) (dg := dg) (f := F) hc hΓ ((QuotientGroup.mk'_surjective _).comp D.coverMap_surjective)
    μ α (fun i => ω i.val) hω (hq.comp D.continuous_coverMap) hn ρ hρ hi
    (fun i => fullProduct_separate hx (his i) (fun _ _ => Classical.propDecidable _))
  exact ⟨c, fun a w' hw' => hc' a (w' j) (hw' j).choose_spec.2⟩

end Sector
end Langlands.KazhdanPatterson
