import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorFactor
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTwistedConvolution
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorTrace

/-! # Sector factorization in local coordinates -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter _root_.Topology Global QuotientIntegration HarmonicAnalysis Hecke Hecke.HeckeAlgebra
open NormalizedTwoCocycle.Extension (projection inl)
open scoped RestrictedProduct Classical
attribute [local instance] trivialCoefficientAction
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

variable [∀ i, MeasurableSpace (D.localCocycle i).Extension]
  [∀ i, BorelSpace (D.localCocycle i).Extension]
  {I : Type} [Fintype I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, TotallyDisconnectedSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]

/-- A scalar multiplying the local characters in prescribed coordinates
at a finite list of distinct places. The other local factors are fixed,
while the global representative of the central character may change. -/
def HasKPTwistedSectorFactor (hν : IsKPQuotientRightInvariant D σ ν) (C : Set (Submodule ℂ H))
    (t : KPTraceCentralTest Γ) (dg : Measure M) (F : ∀ i, (D.localCocycle i).Extension → ℂ)
    (j : C) (v : I ↪ V) (e : ∀ i, L (v i) ≃ₜ* G i)
    (α : ∀ k, Measure (Subgroup.center (L k))) (ω : ∀ k, Subgroup.center (L k) →* ℂˣ)
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ (G i) (U i)) (hρ : ∀ i, IsAdmissible (ρ i)) (c : ℂ) : Prop :=
  ∀ (a : ∀ i, SchwartzBruhat (G i)) {F' : ∀ i, (D.localCocycle i).Extension → ℂ}
    {w' : C → ℂ} {s : KPTraceCentralTest Γ}, t.ω = s.ω → t.μ = s.μ →
    (∀ i, F' (v i) = centerAverage (α (v i)) (ω (v i)) ((a i : G i → ℂ) ∘ e i)) →
    (∀ k ∉ Set.range v, F' k = F k) → HasKPSectorWeights hν C s dg F' w' →
    w' j = (∏ i, Character.distribution (μ i) (ρ i) (hρ i) (a i)) * c

include hr hOpen hπ hA hσ

set_option maxHeartbeats 2500000 in
/-- Pull back the local models and their Haar measures before applying
sector factorization. The original measures occur without extra scalars. -/
theorem HasKPSectorWeights.exists_twisted_factor (hw : HasKPSectorWeights hν C t dg F w)
    {ω : ∀ i, Subgroup.center (L i) →* ℂˣ} (hp : HasKPFullProducts p t ω)
    (hf : IsKPRestrictedTest D.liftedLevel ω F) (j : C)
    (v : I ↪ V) (e : ∀ i, L (v i) ≃ₜ* G i) [∀ i, SecondCountableTopology (G i)]
    (ι : ∀ i, G i →* D.cocycle.Extension)
    (he : ∀ i x, ι i x = D.localEmbedding (v i) ((e i).symm x))
    (α : ∀ k, Measure (Subgroup.center (L k)))
    [∀ k, IsFiniteMeasureOnCompacts (α k)] [∀ k, (α k).IsMulRightInvariant]
    (hω : ∀ k, Continuous (ω k))
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    (ρ : ∀ i, Representation ℂ (G i) (U i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (hi : ∀ i, (ρ i).IsIrreducible)
    (his : ∀ i, IsKPL2RightTranslationIsotypic ν hν (ρ i) (ι i) j.val) :
    ∃ c, HasKPTwistedSectorFactor hν C t dg F j v e α ω μ ρ hρ c := by
  let Y := Finset.univ.map v
  let g : I ≃ Y := Equiv.ofBijective (fun i => ⟨v i, Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
    ⟨fun _ _ h => v.injective (congrArg Subtype.val h), by
      intro k
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp k.property
      exact ⟨i,Subtype.ext hi⟩⟩
  have hd : ∀ k : Y, ∃ d : L k.val ≃ₜ* G (g.symm k),
      (∀ x, ι (g.symm k) x = D.localEmbedding k.val (d.symm x)) ∧
      ∀ (a : ∀ i, SchwartzBruhat (G i)) (F' : ∀ i, (D.localCocycle i).Extension → ℂ),
        (∀ i, F' (v i) = centerAverage (α (v i)) (ω (v i)) ((a i : G i → ℂ) ∘ e i)) →
        F' k.val = centerAverage (α k.val) (ω k.val)
          ((a (g.symm k) : G (g.symm k) → ℂ) ∘ d) := by
    intro k
    obtain ⟨i,rfl⟩ := g.surjective k
    rw [g.symm_apply_apply]
    exact ⟨e i, he i, fun _ _ h => h i⟩
  choose d hι ha using hd
  have : ∀ k : Y, T2Space (L k.val) := fun k => (d k).toHomeomorph.isEmbedding.t2Space
  have : ∀ k : Y, LocallyCompactSpace (L k.val) :=
    fun k => (d k).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have : ∀ k : Y, SecondCountableTopology (L k.val) :=
    fun k => (d k).toHomeomorph.isEmbedding.secondCountableTopology
  have : ∀ k : Y, TotallyDisconnectedSpace (L k.val) :=
    fun k => (d k).toHomeomorph.symm.totallyDisconnectedSpace
  let η := fun k : Y => (μ (g.symm k)).map (d k).symm
  have : ∀ k, (η k).IsHaarMeasure := fun k => (d k).symm.isHaarMeasure_map _
  have : ∀ k, (η k).IsMulRightInvariant := fun k => isMulRightInvariant_map (d k).symm _
  have hm : ∀ k : Y, MeasurePreserving (d k) (η k) (μ (g.symm k)) := by
    intro k
    refine ⟨(d k).continuous.measurable, ?_⟩
    unfold η
    rw [Measure.map_map (show Measurable (d k) from (d k).continuous.measurable)
      (show Measurable (d k).symm from (d k).symm.continuous.measurable),
      show (d k ∘ (d k).symm) = id from funext (d k).apply_symm_apply, Measure.map_id]
  have hpull := fun k : Y => isAdmissible_comp_continuousMulEquiv _ (d k) (hρ (g.symm k))
  obtain ⟨c,hc⟩ := hw.exists_factor hr hOpen hπ hA hσ hp hf j Y η (fun k => α k.val)
    (fun k => hω k.val) (fun k => (ρ (g.symm k)).comp (d k).toMonoidHom) hpull
    (fun k => (isIrreducible_comp_continuousMulEquiv_iff _ (d k)).mpr (hi (g.symm k)))
    (fun k => (his (g.symm k)).comp_group (d k).toMonoidHom _ (fun x =>
      (hι k (d k x)).trans (congrArg (D.localEmbedding k.val) ((d k).symm_apply_apply x))))
  refine ⟨c, ?_⟩
  intro a F' w' s hω' hμ' hon hoff hw'
  let b := fun k : Y => TestFunction.pullback (d k).toHomeomorph (a (g.symm k))
  have hF : kpTestPatch Y F (fun k => centerAverage (α k.val) (ω k.val) (b k)) = F' := by
    funext k
    by_cases hk : k ∈ Y
    · rw [kpTestPatch, dite_eq_left hk]
      exact (ha ⟨k,hk⟩ a F' hon).symm
    rw [kpTestPatch, dite_eq_right hk]
    exact (hoff k (fun ⟨i,hi⟩ => hk (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,hi⟩))).symm
  rw [hc b w' (hF.symm ▸ hw'.reference hω' hμ')]
  congr 1
  exact Fintype.prod_equiv g.symm _ _ (fun k => Character.distribution_pullback (d k) _ _ (hm k)
    _ (hρ (g.symm k)) (hpull k) (a (g.symm k)))

end Sector
end Langlands.KazhdanPatterson
